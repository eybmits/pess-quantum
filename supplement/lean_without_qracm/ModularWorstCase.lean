import Historical.ModularLowWork
import Historical.ModularDenseWork
import Historical.ModularWorkBudget
import Historical.ModularPrefixWork

/-! The ordinary-RAM modular algorithm, with a signed word input, uses
bounded fair-bit draws, the native excess sampler, and classical addressing.
The ambient dimension is computed solely from the modulus, not from the
unknown deficit. Every attempted history is included in the work bound. -/
namespace PESS.ModularWorstCase
open scoped BigOperators
open PaperModular HybridExecution DenseBin DenseAlgorithmLaw IntegerHeadlineBudget
open IntegerHeadlineThreshold IntegerFairComposition ModularWorkBudget Polynomial

noncomputable section
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
attribute [local irreducible] ModularLowWork.polynomial ModularDenseWork.polynomial IntegerQuantumRun.bitPolynomial

abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def Collision {n : ℕ} (q : ℕ) (a : Fin n → ℤ) (z : Pair n) : Prop :=
  z.1 ≠ z.2 ∧ (∑ i∈z.1, (a i : ZMod q)) = ∑ i∈z.2, (a i : ZMod q)

private def decode {n q : ℕ} [NeZero q] (hp : q < 2^n) {ws : List ℕ}
    (w : ModularBranchLaw.Witness ws) : Pair n :=
  let hm := (prefix_bounds (NeZero.pos q) hp).1
  ((ModularPrefixWork.decode hm w.1.val).1,(ModularPrefixWork.decode hm w.2.val).1)

private def law {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :=
  let v := ambient (prefixLength q)
  let cut := (ModularPrefixWork.prepare q a).1
  AlgorithmComposition.push (IntegerFairOriginal.joined v q cut.1 cut.2) (decode hp)

private theorem joined_correct (v q : ℕ) [NeZero q] (l r : List ℕ)
    (fit : q < 2^(l++r).length) (len : (l++r).length ≤ v)
    (scope : (2^(l++r).length)^2 < 256*2^v*(2^budgetBits v)^2) (red : ∀ x∈l++r,x<q) :
    (2:ℝ)/3 ≤ success (IntegerFairOriginal.joined v q l r) ∧
      ∀ u, ¬PaddedDense.originalSolution (l++r) q (ModularBranchLaw.raw u) →
        (IntegerFairOriginal.joined v q l r).weight (some u)=0 := by
  constructor
  · by_cases e : PaperSimpleSampler.binaryExcess (PivotAccess.residueWeights (q:=q) (l++r)) ≤ 2^(2*budgetBits v)
    · exact (IntegerMeasuredFair.clipped_success l r q _ (rad_le _) (budgetBits v) fit (Or.inr e)).trans
        (AlgorithmComposition.success_then_first ..)
    · have hi : (2^budgetBits v)^2 ≤ PaperSimpleSampler.binaryExcess (PivotAccess.residueWeights (q:=q) (l++r)) := by
        rw [← pow_mul,Nat.mul_comm]; exact le_of_not_ge e
      exact (ModularDenseWork.high_wins v q _ len scope red hi).trans (AlgorithmComposition.success_then_second ..)
  · apply QuantumUniformSolver.thenLaw_support
    · apply IntegerMeasuredFair.low_invalid
    · apply ModularBranchLaw.push_invalid

private theorem law_correct {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    (2:ℝ)/3 ≤ success (law q a hp) ∧
      ∀ u, ¬Collision q a u → (law q a hp).weight (some u)=0 := by
  let xs := ModularOriginalMasks.words q a
  let m := prefixLength q
  let v := ambient m
  let h := block v xs.length
  let l := (ModularPrefixWork.prepare q a).1.1
  let r := (ModularPrefixWork.prepare q a).1.2
  have parts : (l,r) = (xs.take h,xs.drop h) := by
    simpa only [h,xs,ModularOriginalMasks.words_length,m,v] using (ModularPrefixWork.prepare_spec q a).1
  have left : l = xs.take h := congrArg Prod.fst parts
  have right : r = xs.drop h := congrArg Prod.snd parts
  have lr : l++r=xs := by rw [left,right,List.take_append_drop]
  have size : (l++r).length=m := lr ▸ ModularOriginalMasks.words_length q a
  obtain ⟨_,fit,_,red⟩ := ModularOriginalMasks.reduced_prefix a (NeZero.pos q) hp
  obtain ⟨win,sound⟩ := joined_correct v q l r (lr ▸ fit) (size ▸ length_le m)
    (size ▸ population_small m) (lr ▸ red)
  constructor
  · rw [law,AlgorithmComposition.push_success]; exact win
  · apply AlgorithmComposition.push_support _ _ _ _ sound
    intro w good
    have hg : PaddedDense.originalSolution xs q (ModularBranchLaw.raw w) := lr ▸ good
    simpa only [decode,Collision,ModularPrefixWork.decode_value,ModularBranchLaw.raw] using
      ModularOriginalMasks.signed_solution a hp _ hg

def phasePolynomial : ℕ[X] := ModularPrefixWork.polynomial + (ModularLowWork.polynomial + ModularDenseWork.polynomial)

/-- The measured and dense implementations can be replaced while retaining
this signed-input prefix preparation and original-index decoding. -/
abbrev MeasuredPhase (v : ℕ) := Low v (ModularLowWork.polynomial.eval v*2^budgetBits v)
  (IntegerQuantumRun.bitPolynomial.eval v)

abbrev DensePhase (v : ℕ) := ∀ (q : ℕ) (ws : List ℕ), ws.length≤v → q<2^ws.length →
  (∀ x∈ws,x<q) → Phase (IntegerFairOriginal.high v q ws) (ModularDenseWork.polynomial.eval v*2^budgetBits v)
    (IntegerQuantumRun.bitPolynomial.eval v)

private def phase {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (measured : MeasuredPhase (ambient (prefixLength q)) := ModularLowWork.phase _)
    (dense : DensePhase (ambient (prefixLength q)) := ModularDenseWork.phase _) :
    let v := ambient (prefixLength q)
    Phase (law q a hp) (phasePolynomial.eval v*2^budgetBits v) (IntegerQuantumRun.bitPolynomial.eval v) := by
  let xs := ModularOriginalMasks.words q a
  let m := prefixLength q
  let v := ambient m
  let h := block v xs.length
  let l := (ModularPrefixWork.prepare q a).1.1
  let r := (ModularPrefixWork.prepare q a).1.2
  have parts : (l,r) = (xs.take h,xs.drop h) := by
    simpa only [h,xs,ModularOriginalMasks.words_length,m,v] using (ModularPrefixWork.prepare_spec q a).1
  have left : l = xs.take h := congrArg Prod.fst parts
  have right : r = xs.drop h := congrArg Prod.snd parts
  have lr : l++r=xs := by rw [left,right,List.take_append_drop]
  have size : (l++r).length=m := lr ▸ ModularOriginalMasks.words_length q a
  have add : l.length+r.length=xs.length := by simpa only [List.length_append] using congrArg List.length lr
  have split : l.length=min (l.length+r.length) (2*budgetBits v) := by
    rw [add,left]; exact List.length_take.trans (min_eq_left (min_le_left ..))
  obtain ⟨_,fit,_,red⟩ := ModularOriginalMasks.reduced_prefix a (NeZero.pos q) hp
  have len : (l++r).length ≤ v := size ▸ length_le m
  let lo := measured q l r (lr ▸ fit) len split (by simpa only [←List.length_append,size] using population_small m) (lr ▸ red)
  let hi := dense q (l++r) len (lr ▸ fit) (lr ▸ red)
  let P := ((lo.follow hi).post (Option.map (decode hp))).charge (ModularPrefixWork.charge q a)
  apply P.relax
  simp only [phasePolynomial,eval_add,Nat.add_mul]
  exact Nat.add_le_add_right ((ModularPrefixWork.charge_bound a (length_le m)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))) _

def runWith {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (measured : MeasuredPhase (ambient (prefixLength q))) (dense : DensePhase (ambient (prefixLength q))) :=
  (phase q a hp measured dense).exec

def run {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :=
  (phase q a hp).exec

def timePolynomial : ℕ[X] := 1024 * prefixPolynomial phasePolynomial

def qubitPolynomial : ℕ[X] := prefixPolynomial IntegerQuantumRun.bitPolynomial

/-- One execution on every signed promised input. The polynomial factors
depend only on the bit length of the modulus. Both bounds and zero coherent
table reads hold on every history, even when no witness is returned. -/
theorem end_to_end {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let E := run q a hp
    let m := prefixLength q
    (2:ℝ)/3 ≤ E.output.mass (fun o => ∃ z, o=some z ∧ Collision q a z) ∧
    (∀ z, ¬Collision q a z → E.output.weight (some z)=0) ∧
    E.WorkBound (((timePolynomial.eval m:ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25)) ∧
    ∀ h, (E.usage h).activeBits ≤ qubitPolynomial.eval m ∧ (E.usage h).tableReads=0 := by
  let P := phase q a hp
  obtain ⟨win,sound⟩ := law_correct q a hp
  have out : (run q a hp).output=law q a hp := P.output
  refine ⟨?_,out ▸ sound,fun h => (P.work h).trans (scaled_work phasePolynomial q (NeZero.pos q)),?_⟩
  · rw [out]
    apply win.trans
    rw [DenseAlgorithmRejection.mass_eq_sum,Fintype.sum_option]
    simp only [reduceCtorEq,false_and,exists_const,ite_false,zero_add]
    unfold success
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Collision q a z
    · simp [hz]
    · simp [hz,sound z hz]
  · intro h
    obtain ⟨bits,reads⟩ := P.quantum h
    exact ⟨bits.trans (polynomial_le _ _),reads⟩

end
end PESS.ModularWorstCase
