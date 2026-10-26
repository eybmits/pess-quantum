module

public import PESS.QuantumMeasuredCollision

@[expose] public section

/-!
# Uniform collision solver with a measured phase-estimation Fourier primitive

The deterministic dyadic schedule, exact witness checks, failure branches,
512 independent repetitions per guess, and stopping law are all explicit.
No arbitrary-modulus QFT is performed: its measurement is replaced by the
verified binary-register phase-estimation and integer decoder procedure.
Finite-precision gate synthesis and the paper's optimized witness dictionary
cost bounds remain separate from this functional theorem.
-/

namespace PESS.QuantumMeasuredSolver

open scoped BigOperators
open DenseBin ProbabilisticControl QuantumMeasuredCollision
open QuantumUniformSolver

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
    (2 : ℝ) / 3 ≤ ∑ xy, (retryLaw (attemptLaw σ B) 512).weight (some xy) := by
  have h : (1 : ℝ) / 256 ≤ ∑ xy, (attemptLaw σ B).weight (some xy) := by
    change (1 : ℝ) / 256 ≤ ∑ xy : X × X, outputPairWeight σ B xy.1 xy.2
    rw [Fintype.sum_prod_type]
    exact complete_measured_collision_attempt σ B hqX hB hFB hBF
  apply retry_two_thirds
  rw [attempt_sum_some] at h
  norm_num
  linarith

/-- The actual sequential schedule, with independent reset at each attempted guess. -/
noncomputable def scheduleLaw (σ : X → ZMod q) : List ℕ → Law (Option (X × X))
  | [] => failLaw
  | B :: bs => thenLaw (retryLaw (attemptLaw σ B) 512) (scheduleLaw σ bs)

theorem scheduleLaw_support (σ : X → ZMod q) (bs : List ℕ) :
    ∀ xy, ¬ validPair σ xy → (scheduleLaw σ bs).weight (some xy) = 0 := by
  induction bs with
  | nil => intro xy h; rfl
  | cons B bs ih =>
      exact thenLaw_support _ _ (validPair σ)
        (retry_preserves_support _ _ (attemptLaw_support σ B) 512) ih

theorem scheduleLaw_failure_le_member (σ : X → ZMod q) (bs : List ℕ) (B : ℕ)
    (hB : B ∈ bs) :
    (scheduleLaw σ bs).weight none ≤ (retryLaw (attemptLaw σ B) 512).weight none := by
  induction bs with
  | nil => simp at hB
  | cons C bs ih =>
      rcases List.mem_cons.mp hB with h | h
      · subst C
        exact thenLaw_failure_le_first _ _
      · exact (thenLaw_failure_le_second _ _).trans (ih h)

/-- A single uniform measured-phase algorithm. Its schedule does not know the excess. -/
noncomputable def solverLaw (σ : X → ZMod q) : Law (Option (X × X)) :=
  scheduleLaw σ (guessSchedule (Fintype.card X))

/-- Functional correctness of the full measured-phase algorithm, including all guesses,
failure branches, exact witness checks, fresh repetitions, and stopping.
-/
theorem uniform_measured_solver_correct (σ : X → ZMod q) (hqX : q < Fintype.card X) :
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

end PESS.QuantumMeasuredSolver
