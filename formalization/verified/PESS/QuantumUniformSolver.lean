module

public import PESS.QuantumCollisionCorrectness
public import PESS.ProbabilisticControl

@[expose] public section

/-!
# A uniform ideal collision solver, with no excess oracle

The deterministic schedule uses only the finite input population. Each
dyadic guess runs the verified Fourier-and-two-search attempt with 256
fresh repetitions, stopping at the first validated pair. A correct scale
exists in the schedule, so the complete normalized output law succeeds
with probability at least two thirds.

This theorem concerns the exact ideal operations already defined in the
component modules, on an explicitly padded power-of-two register. It does not certify the paper's time-space tradeoff:
the witness search here uses the full input domain, and exact preparation,
Fourier transforms, and reflections have not been synthesized into the
finite-precision circuit and coherent-table model of the paper.
-/

namespace PESS.QuantumUniformSolver

open scoped BigOperators
open DenseBin ProbabilisticControl QuantumCollisionCorrectness

variable {α : Type*} [Fintype α]

noncomputable def failLaw : Law (Option α) where
  weight := fun o => match o with | none => 1 | some _ => 0
  weight_nonneg := by intro o; cases o <;> norm_num
  weight_sum := by simp [Fintype.sum_option]

/-- Execute the second independent law precisely when the first one fails. -/
noncomputable def thenLaw (a b : Law (Option α)) : Law (Option α) where
  weight := fun o => match o with
    | none => a.weight none * b.weight none
    | some x => a.weight (some x) + a.weight none * b.weight (some x)
  weight_nonneg := by
    intro o
    cases o with
    | none => exact mul_nonneg (a.weight_nonneg _) (b.weight_nonneg _)
    | some x => exact add_nonneg (a.weight_nonneg _) (mul_nonneg (a.weight_nonneg _) (b.weight_nonneg _))
  weight_sum := by
    rw [Fintype.sum_option]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [attempt_sum_some, attempt_sum_some]
    ring

theorem thenLaw_failure_le_first (a b : Law (Option α)) :
    (thenLaw a b).weight none ≤ a.weight none := by
  change a.weight none * b.weight none ≤ a.weight none
  exact (mul_le_mul_of_nonneg_left (failure_le_one b) (a.weight_nonneg _)).trans_eq (mul_one _)

theorem thenLaw_failure_le_second (a b : Law (Option α)) :
    (thenLaw a b).weight none ≤ b.weight none := by
  change a.weight none * b.weight none ≤ b.weight none
  exact (mul_le_mul_of_nonneg_right (failure_le_one a) (b.weight_nonneg _)).trans_eq (one_mul _)

theorem thenLaw_support (a b : Law (Option α)) (valid : α → Prop)
    (ha : ∀ x, ¬ valid x → a.weight (some x) = 0)
    (hb : ∀ x, ¬ valid x → b.weight (some x) = 0) :
    ∀ x, ¬ valid x → (thenLaw a b).weight (some x) = 0 := by
  intro x hx
  simp only [thenLaw, ha x hx, hb x hx, mul_zero, add_zero]

variable {q : ℕ} [NeZero q] {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- Add the failed-measurement mass to the explicit attempt's verified pair weights. -/
noncomputable def attemptLaw (σ : X → ZMod q) (B : ℕ) : Law (Option (X × X)) where
  weight := fun o => match o with
    | none => 1 - ∑ x, ∑ y, outputPairWeight σ B x y
    | some xy => outputPairWeight σ B xy.1 xy.2
  weight_nonneg := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr (outputPairWeight_sum_le_one σ B)
    | some xy => exact outputPairWeight_nonneg σ B xy.1 xy.2
  weight_sum := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    ring

def validPair (σ : X → ZMod q) (xy : X × X) : Prop :=
  xy.1 ≠ xy.2 ∧ σ xy.1 = σ xy.2

theorem attemptLaw_support (σ : X → ZMod q) (B : ℕ) :
    ∀ xy, ¬ validPair σ xy → (attemptLaw σ B).weight (some xy) = 0 := by
  intro xy h
  change outputPairWeight σ B xy.1 xy.2 = 0
  by_contra hn
  exact h (outputPairWeight_valid σ B xy.1 xy.2 hn)

theorem repeated_attempt_success (σ : X → ZMod q) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    (2 : ℝ) / 3 ≤ ∑ xy, (retryLaw (attemptLaw σ B) 256).weight (some xy) := by
  apply retry_256
  change (1 : ℝ) / 128 ≤ ∑ xy : X × X, outputPairWeight σ B xy.1 xy.2
  rw [Fintype.sum_prod_type]
  exact complete_ideal_collision_attempt σ B hqX hB hFB hBF

/-- The actual sequential schedule, with independent reset at each attempted guess. -/
noncomputable def scheduleLaw (σ : X → ZMod q) : List ℕ → Law (Option (X × X))
  | [] => failLaw
  | B :: bs => thenLaw (retryLaw (attemptLaw σ B) 256) (scheduleLaw σ bs)

theorem scheduleLaw_support (σ : X → ZMod q) (bs : List ℕ) :
    ∀ xy, ¬ validPair σ xy → (scheduleLaw σ bs).weight (some xy) = 0 := by
  induction bs with
  | nil => intro xy h; rfl
  | cons B bs ih =>
      exact thenLaw_support _ _ (validPair σ)
        (retry_preserves_support _ _ (attemptLaw_support σ B) 256) ih

theorem scheduleLaw_failure_le_member (σ : X → ZMod q) (bs : List ℕ) (B : ℕ)
    (hB : B ∈ bs) :
    (scheduleLaw σ bs).weight none ≤ (retryLaw (attemptLaw σ B) 256).weight none := by
  induction bs with
  | nil => simp at hB
  | cons C bs ih =>
      rcases List.mem_cons.mp hB with h | h
      · subst C
        exact thenLaw_failure_le_first _ _
      · exact (thenLaw_failure_le_second _ _).trans (ih h)

/-- All powers of two from 1 through the first power above twice the population. -/
def guessSchedule (N : ℕ) : List ℕ :=
  (List.range (Nat.log2 N + 2)).map (fun i => 2 ^ i)

omit [DecidableEq X] in
omit [Nonempty X] in
theorem excess_le_population (σ : X → ZMod q) :
    ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ Fintype.card X := by
  rw [← IdealSampler.population_multiplicity σ]
  apply Finset.sum_le_sum
  intro r hr
  exact Nat.sub_le _ _

theorem guessSchedule_has_correct_scale (N F : ℕ) (hF : 0 < F) (hFN : F ≤ N) :
    ∃ B ∈ guessSchedule N, 0 < B ∧ F ≤ B ∧ B ≤ 2 * F := by
  let i := Nat.log2 F + 1
  let B := 2 ^ i
  have hN : N ≠ 0 := by omega
  have hlog : Nat.log2 F ≤ Nat.log2 N :=
    (Nat.le_log2 hN).2 ((Nat.log2_self_le hF.ne').trans hFN)
  refine ⟨B, ?_, by positivity, (Nat.lt_log2_self (n := F)).le, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨i, List.mem_range.mpr (by omega), rfl⟩
  · change 2 ^ (Nat.log2 F + 1) ≤ 2 * F
    rw [pow_succ]
    nlinarith [Nat.log2_self_le hF.ne']

/-- A single uniform ideal algorithm. Its schedule does not know the excess. -/
noncomputable def solverLaw (σ : X → ZMod q) : Law (Option (X × X)) :=
  scheduleLaw σ (guessSchedule (Fintype.card X))

/-- Functional correctness of the full ideal algorithm, including all guesses,
failure branches, exact witness checks, fresh repetitions, and stopping.
-/
theorem uniform_ideal_solver_correct (σ : X → ZMod q) (hqX : q < Fintype.card X) :
    (∀ xy, ¬ validPair σ xy → (solverLaw σ).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ ∑ xy, (solverLaw σ).weight (some xy) := by
  refine ⟨scheduleLaw_support σ _, ?_⟩
  obtain ⟨B, hmem, hB, hFB, hBF⟩ := guessSchedule_has_correct_scale (Fintype.card X)
    (ExcessProfile.excess (ExcessFourier.multiplicity σ))
    (IdealSampler.excess_pos_of_pigeonhole σ hqX) (excess_le_population σ)
  have hsucc := repeated_attempt_success σ B hqX hB hFB hBF
  have hfail := scheduleLaw_failure_le_member σ _ B hmem
  rw [attempt_sum_some] at hsucc ⊢
  change (2 : ℝ) / 3 ≤ 1 - (scheduleLaw σ (guessSchedule (Fintype.card X))).weight none
  linarith

end PESS.QuantumUniformSolver
