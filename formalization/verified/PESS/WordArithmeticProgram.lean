module

public import PESS.QuantumAIGArithmeticCost
public import PESS.AIGArithmetic
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Ult
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Eq

@[expose] public section

/-!
# A shared-register arithmetic program and its actual Boolean compiler

Every instruction reads only earlier fixed-width words and appends one
result. Compilation extends one cached AIG, preserving all earlier words.
Thus repeated intermediate values are references, not repeated expression
trees. The program has independent BitVec semantics and a literal Std
bitblaster implementation with an explicit graph-size bound.
-/

namespace PESS.WordArithmeticProgram

open scoped BigOperators
open Std.Sat Std.Tactic.BVDecide BVExpr.bitblast
open QuantumAIGCost QuantumAIGVectorCost QuantumAIGArithmeticCost

set_option maxHeartbeats 2500000

inductive Op (w n : ℕ) where
  | const (value : BitVec w)
  | copy (source : Fin n)
  | bitnot (source : Fin n)
  | add (left right : Fin n)
  | subtract (left right : Fin n)
  | multiply (left right : Fin n)
  | divide (left right : Fin n)
  | remainder (left right : Fin n)
  | less (left right : Fin n)
  | equal (left right : Fin n)
  | select (condition left right : Fin n)

def booleanWord (w : ℕ) (b : Bool) : BitVec w := if b then 1 else 0

def Op.eval {w n : ℕ} (op : Op w n) (values : Fin n → BitVec w) : BitVec w :=
  match op with
  | .const v => v
  | .copy i => values i
  | .bitnot i => ~~~(values i)
  | .add i j => values i + values j
  | .subtract i j => values i - values j
  | .multiply i j => values i * values j
  | .divide i j => values i / values j
  | .remainder i j => values i % values j
  | .less i j => booleanWord w (BitVec.ult (values i) (values j))
  | .equal i j => booleanWord w (values i == values j)
  | .select c i j => if (values c).getLsbD 0 then values i else values j

def Op.cost {w n : ℕ} : Op w n → ℕ
  | .const _ | .copy _ | .bitnot _ => 0
  | .add _ _ => 12 * w
  | .subtract _ _ => 24 * w
  | .multiply _ _ => 15 * w ^ 2
  | .divide _ _ | .remainder _ _ => 36 * w ^ 2 + 7 * w
  | .less _ _ => 6 * w
  | .equal _ _ => 4 * w
  | .select _ _ _ => 3 * w

theorem Op.cost_bound {w n : ℕ} (op : Op w n) : op.cost ≤ 43 * (w + 1) ^ 2 := by
  have hsq : w ^ 2 ≤ (w + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ w) 2
  have hlin : w ≤ (w + 1) ^ 2 := by
    simpa only [pow_two] using (Nat.le_succ w).trans (Nat.le_mul_self (w + 1))
  cases op <;> simp only [Op.cost] <;> omega

variable {α : Type} [Hashable α] [DecidableEq α]

/-- A Boolean circuit output represented in the low bit of a complete word. -/
def wordOfRef {w : ℕ} (aig : AIG α) (r : AIG.Ref aig) : AIG.RefVec aig w where
  refs := Vector.ofFn (fun i : Fin w =>
    let b := if i.val = 0 then r else aig.mkConstCached false
    AIG.Fanin.mk b.gate b.invert)
  hrefs := by
    intro i hi
    simp only [Vector.getElem_ofFn]
    split <;> simp [AIG.Ref.hgate]

theorem wordOfRef_get {w : ℕ} (aig : AIG α) (r : AIG.Ref aig) (i : ℕ) (hi : i < w) :
    (wordOfRef (w := w) aig r).get i hi = if i = 0 then r else aig.mkConstCached false := by
  simp only [wordOfRef, AIG.RefVec.get, Vector.getElem_ofFn]
  split_ifs <;> simp only [AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]

theorem wordOfRef_denote {w : ℕ} (aig : AIG α) (r : AIG.Ref aig)
    (assignment : α → Bool) (i : ℕ) (hi : i < w) :
    AIG.denote assignment ⟨aig, (wordOfRef (w := w) aig r).get i hi⟩ =
      (booleanWord w (AIG.denote assignment ⟨aig, r⟩)).getLsbD i := by
  rw [wordOfRef_get]
  have hw : 0 < w := by omega
  by_cases hz : i = 0
  · subst i
    cases hd : AIG.denote assignment ⟨aig, r⟩ <;> simp [booleanWord, hd, hw]
  · cases hd : AIG.denote assignment ⟨aig, r⟩ <;> simp [hz, booleanWord, hw]

/-- A step carries the exact prefix proof needed to retain all previous registers. -/
structure Step (old : AIG α) (w : ℕ) where
  aig : AIG α
  out : AIG.RefVec aig w
  preserves : AIG.IsPrefix old.decls aig.decls

variable {w n : ℕ} [NeZero w]

/-- The selected library operators are actual graph builders, not oracle declarations. -/
def compileOp (aig : AIG α) (refs : Fin n → AIG.RefVec aig w) (op : Op w n) : Step aig w :=
  match op with
  | .const v => ⟨aig, blastConst aig v, AIG.IsPrefix.rfl⟩
  | .copy i => ⟨aig, refs i, AIG.IsPrefix.rfl⟩
  | .bitnot i =>
    let s := blastNot aig (refs i)
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastNot) _ _⟩
  | .add i j =>
    let s := blastAdd aig ⟨refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastAdd) _ _⟩
  | .subtract i j =>
    let s := blastSub aig ⟨refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastSub) _ _⟩
  | .multiply i j =>
    let s := blastMul aig ⟨refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) _ _⟩
  | .divide i j =>
    let s := blastUdiv aig ⟨refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastUdiv) _ _⟩
  | .remainder i j =>
    let s := blastUmod aig ⟨refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := blastUmod) _ _⟩
  | .less i j =>
    let s := BVPred.mkUlt aig ⟨refs i, refs j⟩
    ⟨s.aig, wordOfRef s.aig s.ref, AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkUlt) _ _⟩
  | .equal i j =>
    let s := BVPred.mkEq aig ⟨refs i, refs j⟩
    ⟨s.aig, wordOfRef s.aig s.ref, AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkEq) _ _⟩
  | .select c i j =>
    let s := AIG.RefVec.ite aig ⟨(refs c).get 0 (Nat.pos_of_ne_zero (NeZero.ne w)), refs i, refs j⟩
    ⟨s.aig, s.vec, AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) _ _⟩

theorem compileOp_size (aig : AIG α) (refs : Fin n → AIG.RefVec aig w) (op : Op w n) :
    (compileOp aig refs op).aig.decls.size ≤ aig.decls.size + op.cost := by
  cases op with
  | const v => rfl
  | copy i => rfl
  | bitnot i => simp only [compileOp, Op.cost, blastNot_size, Nat.add_zero, le_refl]
  | add i j => exact blastAdd_upper _ _
  | subtract i j => exact blastSub_upper _ _
  | multiply i j => exact blastMul_upper _ _
  | divide i j => simpa only [compileOp, Op.cost, Nat.add_assoc] using blastUdiv_upper aig ⟨refs i, refs j⟩
  | remainder i j => simpa only [compileOp, Op.cost, Nat.add_assoc] using blastUmod_upper aig ⟨refs i, refs j⟩
  | less i j => exact mkUlt_upper aig ⟨refs i, refs j⟩
  | equal i j => exact mkEq_upper aig ⟨refs i, refs j⟩
  | select c i j => exact ite_upper _ _

/-- Independent finite-word semantics agrees with every computed output bit. -/
theorem compileOp_correct (aig : AIG α) (refs : Fin n → AIG.RefVec aig w)
    (op : Op w n) (values : Fin n → BitVec w) (assignment : α → Bool)
    (hvalues : ∀ r i (hi : i < w), AIG.denote assignment ⟨aig, (refs r).get i hi⟩ = (values r).getLsbD i)
    (i : ℕ) (hi : i < w) :
    AIG.denote assignment ⟨(compileOp aig refs op).aig, (compileOp aig refs op).out.get i hi⟩ =
      (op.eval values).getLsbD i := by
  cases op with
  | const v => exact denote_blastConst aig v assignment i hi
  | copy r => exact hvalues r i hi
  | bitnot r =>
    change AIG.denote assignment ⟨(blastNot aig (refs r)).aig, (blastNot aig (refs r)).vec.get i hi⟩ = _
    rw [denote_blastNot, hvalues]
    simp only [Op.eval, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  | add r s => exact denote_blastAdd aig (values r) (values s) assignment ⟨refs r, refs s⟩ (hvalues r) (hvalues s) i hi
  | subtract r s => exact denote_blastSub aig (values r) (values s) assignment ⟨refs r, refs s⟩ (hvalues r) (hvalues s) i hi
  | multiply r s => exact denote_blastMul aig (values r) (values s) assignment ⟨refs r, refs s⟩ (hvalues r) (hvalues s) i hi
  | divide r s => exact denote_blastUdiv aig (values r) (values s) assignment ⟨refs r, refs s⟩ (hvalues r) (hvalues s) i hi
  | remainder r s => exact denote_blastUmod aig (values r) (values s) assignment ⟨refs r, refs s⟩ (hvalues r) (hvalues s) i hi
  | less r s =>
    simp only [compileOp, Op.eval]
    rw [wordOfRef_denote, BVPred.mkUlt_denote_eq aig (values r) (values s) _ assignment (hvalues r) (hvalues s)]
  | equal r s =>
    simp only [compileOp, Op.eval]
    rw [wordOfRef_denote, BVPred.mkEq_denote_eq aig _ assignment (values r) (values s) (hvalues r) (hvalues s)]
  | select c r s =>
    change AIG.denote assignment ⟨(AIG.RefVec.ite aig _).aig, (AIG.RefVec.ite aig _).vec.get i hi⟩ = _
    rw [AIG.RefVec.denote_ite, hvalues c, hvalues r, hvalues s]
    cases hc : (values c).getLsbD 0 <;> simp [Op.eval, hc]

end PESS.WordArithmeticProgram
