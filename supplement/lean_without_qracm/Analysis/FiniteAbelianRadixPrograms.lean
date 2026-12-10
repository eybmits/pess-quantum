import Analysis.FiniteAbelianDigitProgram
import Analysis.FiniteAbelianWordAction
import PESS.RawWordNative

/-! Native register arithmetic for converting the padded rank to
separate digit wires and erasing the original rank. -/
namespace PESS.FiniteAbelianRadixPrograms
open scoped BigOperators
open RawProgram RawWordLowering NumericSafeTrace QuantumPaddedExecution QuantumSourceCircuit QuantumCleanCircuit
open FiniteAbelianDigitProgram FiniteAbelianUniform FiniteAbelianCoefficients
noncomputable section
set_option maxHeartbeats 1500000
variable {k n : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]
abbrev Q := ∏ i,q i
instance : NeZero (Q q) := ⟨(Finset.prod_pos fun i _ => NeZero.pos (q i)).ne'⟩
abbrev R := sourceDimension (Q q)
def w := rangeBits q (R q)+1
instance : NeZero (w q) := ⟨by unfold w; omega⟩

def addr (j : Fin (R q)) : Fin 1 → ℤ := fun _ => j.val

def unrank (i : Fin k) : Build 1 Fin :=
  let c := collect q [i] (0:Fin 1) (fun _ => 0)
  ⟨c.out,c.code,c.result i⟩

omit [∀ i,NeZero (q i)] in
theorem unrank_correct (j : Fin (R q)) (i : Fin k) :
    (unrank q i).code.eval (addr q j) (unrank q i).result = (digit q j.val i : ℤ) := by
  simpa [unrank] using collect_correct q [i] (0:Fin 1) (fun _ => 0) (addr q j) j.val rfl i

theorem unrank_safe (j : Fin (R q)) (i : Fin k) : SafeTrace (w q) (unrank q i).code (addr q j) :=
  collect_safe q [i] _ _ _ j.val (R q) rfl j.isLt (by unfold w; omega)

def addTerm (i : Fin k) (reg acc : Fin n) : Build n Fin :=
  ⟨n+3,.step (.const (place q i)) (.step (.multiply reg.castSucc (Fin.last n))
    (.step (.add (acc.castSucc.castSucc) (Fin.last (n+1))) (.done _))),Fin.last _⟩

omit [∀ i,NeZero (q i)] in
private theorem add_correct (i : Fin k) (reg acc : Fin n) (v : Fin n → ℤ) :
    (addTerm q i reg acc).code.eval v (addTerm q i reg acc).result = v acc+v reg*place q i := by
  simp [addTerm,Program.eval,Op.eval]

def accumulate : List (Fin k) → {n : ℕ} → (Fin k → Fin n) → Fin n → Build n Fin
  | [],_,_,acc => .pure acc
  | i::is,_,reg,acc =>
    let t := addTerm q i (reg i) acc
    t.append (accumulate is (fun j => Fin.castLE t.code.le (reg j)) t.result)

omit [∀ i,NeZero (q i)] in
theorem accumulate_correct (is : List (Fin k)) (reg : Fin k → Fin n) (acc : Fin n) (v : Fin n → ℤ) :
    let b := accumulate q is reg acc
    b.code.eval v b.result = v acc+(is.map fun i => v (reg i)*place q i).sum := by
  induction is generalizing n with
  | nil => simp [accumulate,Build.pure,Program.eval]
  | cons i is ih =>
    let t := addTerm q i (reg i) acc
    simp only [accumulate,Build.append,Program.eval_append,ih,add_correct,Program.eval_prefix,
      List.map_cons,List.sum_cons]
    ring

omit [∀ i,NeZero (q i)] in
private theorem accumulate_ring (is : List (Fin k)) (reg : Fin k → Fin n) (acc : Fin n) :
    RingOnly (accumulate q is reg acc).code := by
  induction is generalizing n with
  | nil => trivial
  | cons i is ih =>
    simp only [accumulate,Build.append,ringOnly_append]
    exact ⟨by simp [RingOnly,addTerm],ih _ _⟩

def rank : Build k Fin :=
  let z := Build.emit (Op.const 0 : Op k)
  z.append (accumulate q (List.finRange k) (fun i => Fin.castLE z.code.le i) z.result)

def ints (s : Group q) : Fin k → ℤ := fun i => (s i).val

theorem rank_correct (s : Group q) :
    (rank q).code.eval (ints q s) (rank q).result = (((digits q).symm s).val : ℤ) := by
  simp only [rank,Build.append,Program.eval_append,accumulate_correct,Program.eval_prefix]
  rw [Build.emit_value]
  change 0+((List.finRange k).map fun i => ((s i).val:ℤ)*place q i).sum=_
  rw [zero_add,←List.ofFn_eq_map,List.sum_ofFn]
  let ss : ∀ i,Fin (q i) := fun i => ((ZMod.finEquiv (q i)).symm (s i))
  have hg : ((digits q).symm s).val=(finPiFinEquiv ss).val := rfl
  rw [hg,finPiFinEquiv_apply,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have valLemma (t : ℕ) [NeZero t] (x : ZMod t) : ((ZMod.finEquiv t).symm x).val=x.val := by
    cases t with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ t => rfl
  have hv : (ss i).val = (s i).val := valLemma (q i) (s i)
  simp [place,List.prod_ofFn,hv,Nat.cast_mul]

omit [∀ i,NeZero (q i)] in
theorem rank_safe (s : Group q) : SafeTrace (w q) (rank q).code (ints q s) := by
  apply ringOnly_safe
  simp only [rank,Build.append,ringOnly_append]
  exact ⟨by simp [Build.emit,Program.single,RingOnly],accumulate_ring q _ _ _⟩

omit [∀ i,NeZero (q i)] in
theorem steps (i : Fin k) : (unrank q i).code.steps=4 ∧ (rank q).code.steps=3*k+1 := by
  have count (is : List (Fin k)) {n : ℕ} (reg : Fin k → Fin n) (acc : Fin n) :
      (accumulate q is reg acc).code.steps=3*is.length := by
    induction is generalizing n with
    | nil => rfl
    | cons i is ih =>
      simp only [accumulate,Build.append,Program.steps_append,ih,List.length_cons]
      change 3+3*is.length=3*(is.length+1)
      omega
  constructor
  · simp [unrank,collect_steps]
  · simp [rank,Build.append,Program.steps_append,count,Build.emit,Program.single,Program.steps,Nat.add_comm]

end
end PESS.FiniteAbelianRadixPrograms
