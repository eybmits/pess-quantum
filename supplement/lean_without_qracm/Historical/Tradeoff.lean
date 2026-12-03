import PESS.NativeBinaryExecution

/-! Binary PESS, all admissible table budgets, in the pinned hybrid model.
Every resource bound and the output law refer to the same execution. -/

namespace PESS.PaperTradeoff

open scoped BigOperators
open CarryCore StabilityFourier StabilityProfile DenseBin DenseAlgorithmLaw
open BinaryResourceBounds NativeBinaryExecution HybridExecution

abbrev Mask (n : ℕ) := DigitBox (fun _ : Fin n => 2)

def subset {n : ℕ} (x : Mask n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x.val i = 1)

theorem subset_injective {n : ℕ} : Function.Injective (@subset n) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hm : i ∈ subset x ↔ i ∈ subset y := by rw [h]
  simp only [subset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hx := x.property i
  have hy := y.property i
  change x.val i < 2 at hx
  change y.val i < 2 at hy
  omega

theorem original_sum {n : ℕ} (a : Fin n → ℕ) (x : Mask n) :
    IntegerCoreSchedule.originalKey (fun _ : Fin n => 2) a x =
      ∑ i ∈ subset x, (a i : ℤ) := by
  unfold IntegerCoreSchedule.originalKey weightedSum subset
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hx : x.val i < 2 := x.property i
  by_cases h : x.val i = 1
  · simp [h]
  · have hz : x.val i = 0 := by omega
    simp [hz]

/-- The native implementation specialized to binary digits and any integer budget.
The endpoint exposes ordinary subsets of the original index set. -/
theorem all_budgets (n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (hp : (∑ i, a i) + 1 < 2 ^ n) (S : ℕ) (hS : 1 ≤ S) (hq : S^4 ≤ 2^n) :
    let E := NativeIntegerExecution.run (fun _ : Fin n => 2) a (fun _ => by decide) ha
      (promise n a hp) S hS
    (∀ xy, ¬ (subset xy.1 ≠ subset xy.2 ∧
      (∑ i ∈ subset xy.1, (a i : ℤ)) = ∑ i ∈ subset xy.2, (a i : ℤ)) →
      E.output.weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success E.output ∧
    E.WorkBound ((10^100 : ℝ) * ((n + 11 : ℕ) : ℝ)^80 * (Real.sqrt (2^n : ℕ) / S)) ∧
    E.SpaceBound (10^80 * (n+11)^80) (10^100 * S * (n+11)^80) := by
  let d : Fin n → ℕ := fun _ => 2
  have pop : boxPopulation d = 2^n := binary_population n
  obtain ⟨safe, succ, work, space⟩ := NativeIntegerExecution.end_to_end d a (fun _ => by decide)
    ha (promise n a hp) S hS (pop ▸ hq)
  have hi := input_polynomial n a hp
  have hir : ((MainResourceBounds.inputBits d a + 100 : ℕ) : ℝ)^40 ≤ ((n + 11 : ℕ) : ℝ)^80 := by
    exact_mod_cast hi
  refine ⟨?_, succ, ?_, Execution.space_mono _ space (Nat.mul_le_mul_left _ hi)
    (Nat.mul_le_mul_left _ hi)⟩
  · intro xy bad
    apply safe xy
    rintro ⟨hne, he⟩
    apply bad
    exact ⟨fun h => hne (subset_injective h), (original_sum a xy.1).symm.trans
      (he.trans (original_sum a xy.2))⟩
  · apply Execution.workBound_mono _ work
    rw [pop]
    gcongr

end PESS.PaperTradeoff
