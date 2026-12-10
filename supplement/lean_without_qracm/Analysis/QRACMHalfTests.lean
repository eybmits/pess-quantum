import Historical.WindowCappedHalfTest
import Historical.ResidueFamilyDense

/-! The two noninjective-half tests for Theorem 1.3(a). Original half masks
are embedded by fixing every coordinate in the other half to false. The
algorithm tries both tests, so it never queries injectivity. -/
namespace PESS.QRACMHalfTests

open DenseBin DenseAlgorithmLaw QuantumUniformSolver ProbabilisticControl
open ModularBranchLaw WindowCappedPivot
noncomputable section
open Classical

variable (l r : List ℕ) (q : ℕ) [NeZero q]

def joinWord (a : Word l) (b : Word r) : Word (l++r) :=
  ⟨a.val++b.val, by simp [a.property,b.property]⟩

private def emptyWord (s : List ℕ) : Word s := ⟨List.replicate s.length false, by simp⟩

private def leftPair (xy : Witness l) : Witness (l++r) :=
  (joinWord l r xy.1 (emptyWord r), joinWord l r xy.2 (emptyWord r))

private def rightPair (xy : Witness r) : Witness (l++r) :=
  (joinWord l r (emptyWord l) xy.1, joinWord l r (emptyWord l) xy.2)

omit [NeZero q] in
private theorem full_valid (x y : Word (l++r)) (distinct : x ≠ y)
    (eq : key (l++r) q x = key (l++r) q y) : PaddedDense.originalSolution (l++r) q (raw (x,y)) := by
  refine ⟨x.property,y.property,fun h => distinct (Subtype.ext h),?_⟩
  simpa only [key,ModularBranchLaw.raw,ZMod.val_natCast] using congrArg ZMod.val eq

omit [NeZero q] in
private theorem join_key (x : Word l) (y : Word r) :
    key (l++r) q (joinWord l r x y) = key l q x + key r q y := by
  simp only [key,joinWord,ResidueFamily.selected_append _ _ _ _ x.property,Nat.cast_add]

private theorem left_valid (xy : Witness l) (h : xy.1 ≠ xy.2 ∧ key l q xy.1 = key l q xy.2) :
    PaddedDense.originalSolution (l++r) q (raw (leftPair l r xy)) := by
  unfold leftPair
  apply full_valid
  · intro hn
    apply h.1
    apply Subtype.ext
    have H := congrArg Subtype.val hn
    simpa [joinWord] using H
  · rw [join_key,join_key,h.2]

private theorem right_valid (xy : Witness r) (h : xy.1 ≠ xy.2 ∧ key r q xy.1 = key r q xy.2) :
    PaddedDense.originalSolution (l++r) q (raw (rightPair l r xy)) := by
  unfold rightPair
  apply full_valid
  · intro hn
    apply h.1
    apply Subtype.ext
    have H := congrArg Subtype.val hn
    simpa [joinWord] using H
  · rw [join_key,join_key,h.2]

/-- Stop after the first certified half collision. If neither test returns
one, the caller tries the prepared-factor sampler on the same pair of halves. -/
def tests : Law (Option (Witness (l++r))) :=
  thenLaw (AlgorithmComposition.push (WindowCappedHalfTest.test l q).output (leftPair l r))
    (AlgorithmComposition.push (WindowCappedHalfTest.test r q).output (rightPair l r))

theorem sound (xy : Witness (l++r)) (bad : ¬PaddedDense.originalSolution (l++r) q (raw xy)) :
    (tests l r q).weight (some xy) = 0 := by
  apply thenLaw_support _ _ (fun ab => PaddedDense.originalSolution (l++r) q (raw ab)) _ _ xy bad
  · exact AlgorithmComposition.push_support _ _ _ _ (WindowCappedHalfTest.sound l q) (left_valid l r q)
  · exact AlgorithmComposition.push_support _ _ _ _ (WindowCappedHalfTest.sound r q) (right_valid l r q)

theorem noninjective (bad : ¬(Function.Injective (key l q) ∧ Function.Injective (key r q))) :
    (1:ℝ)/4 ≤ success (tests l r q) := by
  unfold tests
  by_cases il : Function.Injective (key l q)
  · apply le_trans _ (AlgorithmComposition.success_then_second _ _)
    rw [AlgorithmComposition.push_success]
    exact WindowCappedHalfTest.noninjective r q (fun ir => bad ⟨il,ir⟩)
  · apply le_trans _ (AlgorithmComposition.success_then_first _ _)
    rw [AlgorithmComposition.push_success]
    exact WindowCappedHalfTest.noninjective l q il

/-- Four independent tests per input coordinate give the manuscript's
failure bound for unequal representations inside either half. -/
theorem repeated_failure (bad : ¬(Function.Injective (key l q) ∧ Function.Injective (key r q))) :
    (retryLaw (tests l r q) (4*(l.length+r.length))).weight none ≤ (1/2:ℝ)^(l.length+r.length) := by
  have H := noninjective l r q bad
  rw [success,attempt_sum_some] at H
  have failure := show (tests l r q).weight none ≤ 3/4 by linarith
  rw [retry_failure,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg ((tests l r q).weight_nonneg none) 4)
    ((pow_le_pow_left₀ ((tests l r q).weight_nonneg none) failure 4).trans (by norm_num)) _

end
end PESS.QRACMHalfTests
