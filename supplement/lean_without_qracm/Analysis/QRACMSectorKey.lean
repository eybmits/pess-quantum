import Analysis.QRACMConcreteValidateWord
import Analysis.QRACMSectorRank

/-! Native subset-sum arithmetic on the two-sector mask register. Both sums
are evaluated by reversible register programs. Selection and reduction are
performed before the result is XORed into the clean residue register. -/
namespace PESS.QRACMSectorKey
open QRACMSectorRank QRACMConcreteValidateWord WordArithmeticProgram QuantumAngleCircuit QuantumAmplification
open QRACMPrepared ModularBranchLaw WindowCappedPivot
noncomputable section
set_option maxHeartbeats 1200000

private def arithmeticOp {w n : ℕ} : TableWordProgram.Op w n → Op w n
  | .arithmetic op => op
  | .read _ _ => .const 0

private def arithmetic {w n m : ℕ} : TableWordProgram.Program w n m → Program w n m
  | .done n => .done n
  | .step op rest => .step (arithmeticOp op) (arithmetic rest)

private theorem arithmetic_correct {w n m : ℕ} (p : TableWordProgram.Program w n m)
    (empty : p.capturedRecords=0) (v : Fin n → BitVec w) : (arithmetic p).eval v=p.eval v := by
  induction p with
  | done => rfl
  | step op rest ih =>
    obtain ⟨ho,hr⟩ := Nat.add_eq_zero_iff.mp empty
    have H : (arithmeticOp op).eval v=op.eval v := by
      cases op with
      | arithmetic => rfl
      | read t idx => change t.size=0 at ho; simp [arithmeticOp,Op.eval,TableWordProgram.Op.eval,TableWordProgram.Table.read,ho]
    simp only [arithmetic,Program.eval,TableWordProgram.Program.eval,H,ih hr]

private theorem arithmetic_steps {w n m : ℕ} (p : TableWordProgram.Program w n m) : (arithmetic p).steps=p.steps := by
  induction p with
  | done => rfl
  | step op rest ih => simp only [arithmetic,Program.steps,TableWordProgram.Program.steps,ih]

variable (l r : List ℕ) (q : ℕ)
def width := l.length+r.length+(l.sum+r.sum).size+q.size+2

private abbrev leftKey (w : ℕ) := keyCode (w:=w) l (1:Fin 2)
private abbrev rightKey (w : ℕ) := keyCode (w:=w) r (Fin.castLE (leftKey l w).code.le (1:Fin 2))
private abbrev side (w : ℕ) := Fin.castLE ((leftKey l w).code.le.trans (rightKey l r w).code.le) (0:Fin 2)
private abbrev leftReg (w : ℕ) := Fin.castLE (rightKey l r w).code.le (leftKey l w).result
private abbrev stop (w : ℕ) := (rightKey l r w).out

private def tailCode (w : ℕ) : Program w (stop l r w) (stop l r w+3) :=
  .step (.select (side l r w) (rightKey l r w).result (leftReg l r w)) <|
  .step (.const (BitVec.ofNat w q)) <|
  .step (.remainder (Fin.last (stop l r w)).castSucc (Fin.last (stop l r w+1))) <| .done _

def program (w : ℕ) : Program w 2 (stop l r w+3) :=
  ((arithmetic (leftKey l w).code).append (arithmetic (rightKey l r w).code)).append (tailCode l r q w)

def outputs (w : ℕ) (j : Fin w) := (Fin.last (stop l r w+2),j)

def input (w : ℕ) (x : Bool × BitVec (l.length+r.length)) : Fin 2 → BitVec w :=
  ![booleanWord w x.1,BitVec.ofNat w x.2.toNat]

def logical : Word l ⊕ Word r → Bool × BitVec (l.length+r.length)
  | .inl x => (false,wordName (l.length+r.length) x)
  | .inr y => (true,wordName (l.length+r.length) y)

private theorem sourceWord {s : List ℕ} {u w : ℕ} (x : Word s) (h : s.length≤u) :
  BitVec.ofNat w (wordName u x).toNat = BitVec.ofNat w (name x) := by
  have lt := (name_lt x).trans_le (Nat.pow_le_pow_right (by decide) h)
  change PaddedDense.code x.val<2^u at lt
  simp only [wordName,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,name]

private theorem final_value {n w : ℕ} (x y b : Fin n) (v : Fin n → BitVec w) (q : ℕ) :
    let t : Program w n (n+3) := .step (.select b x y) (.step (.const (BitVec.ofNat w q))
      (.step (.remainder (Fin.last n).castSucc (Fin.last (n+1))) (.done _)))
    t.eval v (Fin.last (n+2))=(if (v b).getLsbD 0 then v x else v y)%(BitVec.ofNat w q) := by
  simp [Program.eval,Op.eval]

/-- The selected word, including carries, computes exactly the paper's half key. -/
theorem program_correct [NeZero q] (x : Word l ⊕ Word r) :
    let w := width l r q
    let v := input l r w (logical l r x)
    (program l r q w).eval v (Fin.last (stop l r w+2)) =
      BitVec.ofNat w (x.elim (key l q) (key r q)).val := by
  let w := width l r q
  let v := input l r w (logical l r x)
  let L := leftKey l w
  let R := rightKey l r w
  let lv := L.code.eval v
  let rv := R.code.eval lv
  have wpos : 1<w := by unfold w width; omega
  have qfit : q<2^w := (Nat.lt_size_self q).trans_le (Nat.pow_le_pow_right (by decide) (by unfold w width; omega))
  have total : l.sum+r.sum<2^w := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold w width; omega))
  have first : rv (side l r w)=v 0 := (R.code.eval_prefix lv _).trans (L.code.eval_prefix v 0)
  have left : rv (leftReg l r w)=lv L.result := R.code.eval_prefix lv _
  have mask : lv (Fin.castLE L.code.le (1:Fin 2))=v 1 := L.code.eval_prefix v 1
  change (program l r q w).eval v _=_
  rw [program,Program.eval_append,Program.eval_append,arithmetic_correct _ (keyCode_records ..),arithmetic_correct _ (keyCode_records ..)]
  change (tailCode l r q w).eval rv _=_
  rw [tailCode,final_value,first,left]
  cases x with
  | inl a =>
    have named : v 1=BitVec.ofNat w (name a) := sourceWord a (Nat.le_add_right ..)
    have H := keyCode_correct wpos l (1:Fin 2) v a.val a.property ((name_lt a).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold w width; omega))) named
    have b : (v 0).getLsbD 0=false := by simp [v,input,logical,booleanWord]
    have small : PESSProof.Integer.selectedSum l a.val<2^w := (PESSProof.Integer.selectedSum_le ..).trans_lt ((Nat.le_add_right ..).trans_lt total)
    simp only [b,Bool.false_eq_true,ite_false]
    change lv L.result=BitVec.ofNat w _ at H
    rw [H,SignedWord.ofNat_mod small qfit]
    simp [key,ZMod.val_natCast,w]
  | inr a =>
    have named : v 1=BitVec.ofNat w (name a) := sourceWord a (Nat.le_add_left ..)
    have H := keyCode_correct wpos r _ lv a.val a.property ((name_lt a).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold w width; omega))) (mask.trans named)
    have b : (v 0).getLsbD 0=true := by simp [v,input,logical,booleanWord,show 0<w by omega]
    have small : PESSProof.Integer.selectedSum r a.val<2^w := (PESSProof.Integer.selectedSum_le ..).trans_lt ((Nat.le_add_left ..).trans_lt total)
    simp only [b,ite_true]
    change rv (rightKey l r w).result=BitVec.ofNat w _ at H
    rw [H,SignedWord.ofNat_mod small qfit]
    simp [key,ZMod.val_natCast,w]

theorem steps (w : ℕ) : (program l r q w).steps=7*(l.length+r.length)+5 := by
  simp only [program,Program.steps_append,arithmetic_steps,keyCode_steps]
  change 7*l.length+1+(7*r.length+1)+3=_; omega

end
end PESS.QRACMSectorKey
