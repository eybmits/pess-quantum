module

public import PESS.StabilityReductions
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace PESS.StabilityBranchBudget

/-- The manuscript's visible structural branch constant. -/
def H : ℕ := 128 * 34 ^ 2

/-- Integer branch selection avoids an approximate real comparison. -/
def useKernel (AA N S : ℕ) : Bool := decide (AA * S ≤ H * N)

/-- The threshold is computed with exact natural arithmetic. -/
def threshold (AA N : ℕ) : ℕ := AA ^ 2 ⌈/⌉ (34 ^ 2 * N)

theorem threshold_lower (AA N : ℕ) (hN : 0 < N) :
    AA ^ 2 ≤ 34 ^ 2 * N * threshold AA N := by
  exact (ceilDiv_le_iff_le_mul (by positivity : 0 < 34 ^ 2 * N)).mp le_rfl

theorem threshold_pos (AA N : ℕ) (hA : 0 < AA) (hN : 0 < N) : 0 < threshold AA N := by
  have h := threshold_lower AA N hN
  by_contra hn
  have hz : threshold AA N = 0 := by omega
  rw [hz, Nat.mul_zero] at h
  nlinarith

/-- A guaranteed core passes the integer excess threshold, including the
rounding case in which its excess equals the ceiling. -/
theorem threshold_le_excess (AA N F : ℕ) (hN : 0 < N)
    (hF : AA ^ 2 < 34 ^ 2 * N * F) : threshold AA N ≤ F := by
  exact (ceilDiv_le_iff_le_mul (by positivity : 0 < 34 ^ 2 * N)).mpr hF.le

/-- On the large-structure branch every candidate satisfies the dense
subroutine's budget promise; this uses the actual `<64A` population bound. -/
theorem dense_budget (AA N S M : ℕ) (hA : 0 < AA) (hN : 0 < N)
    (hbranch : H * N < AA * S) (hM : M < 64 * AA) :
    M < S * threshold AA N := by
  have hdel := threshold_lower AA N hN
  have hH : H = 128 * 34 ^ 2 := rfl
  have h1 := Nat.mul_lt_mul_of_pos_right hbranch hA
  have h2 := Nat.mul_le_mul_left S hdel
  have hcoef : 0 < 34 ^ 2 * N := by positivity
  have h3 : 128 * AA < S * threshold AA N := by
    rw [hH] at h1
    nlinarith
  omega

/-- The dense branch's skip test cannot remove a promised candidate. -/
theorem promised_core_not_skipped (AA N F M : ℕ) (hN : 0 < N)
    (hF : AA ^ 2 < 34 ^ 2 * N * F) (hFM : F < M) : threshold AA N < M := by
  exact lt_of_le_of_lt (threshold_le_excess AA N F hN hF) hFM

/-- The quarter-budget condition pays for the fixed table itself. -/
theorem table_absorbed (N S : ℝ) (hN : 0 ≤ N) (hS : 0 < S) (hquarter : S ^ 4 ≤ N) :
    S ≤ Real.sqrt N / S := by
  have hroot := Real.sq_sqrt hN
  have hroot0 := Real.sqrt_nonneg N
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg _
  have hsquare : S ^ 2 ≤ Real.sqrt N := by nlinarith
  apply (le_div_iff₀ hS).mpr
  nlinarith

/-- The fixed-constant resource inequality for the modular-kernel branch.
It is derived from the actual threshold and actual kernel size. -/
theorem kernel_runtime_bound (AA N S M : ℝ) (hN : 0 ≤ N) (hS : 0 < S)
    (hM0 : 0 ≤ M) (hquarter : S ^ 4 ≤ N)
    (hbranch : AA * S ≤ (H : ℝ) * N) (hM : M ≤ 16 * AA) :
    S + Real.sqrt (M / S) ≤ 1601 * (Real.sqrt N / S) := by
  have ht := table_absorbed N S hN hS hquarter
  have hm := mul_le_mul_of_nonneg_right hM hS.le
  have hMS : M * S ≤ 16 * (H : ℝ) * N := by nlinarith
  have hq0 : 0 ≤ M / S := div_nonneg hM0 hS.le
  have hq := Real.sq_sqrt hq0
  have hmul : (S * Real.sqrt (M / S)) ^ 2 = M * S := by
    rw [mul_pow, hq]
    field_simp
  have hNroot := Real.sq_sqrt hN
  have hp : 0 ≤ S * Real.sqrt (M / S) := mul_nonneg hS.le (Real.sqrt_nonneg _)
  have hconst : (16 : ℝ) * H ≤ 1600 ^ 2 := by norm_num [H]
  have htarget : S * Real.sqrt (M / S) ≤ 1600 * Real.sqrt N := by
    have hscale := mul_le_mul_of_nonneg_right hconst hN
    nlinarith [Real.sqrt_nonneg N]
  have hr : Real.sqrt (M / S) ≤ 1600 * (Real.sqrt N / S) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hS).mpr
    nlinarith
  linarith

/-- For a nonenumerated core, the threshold lower bound controls the entire
dense search term by `64·34·sqrt(N)/S`. -/
theorem dense_runtime_bound (AA N S M Delta : ℝ)
    (hA : 0 < AA) (hN : 0 < N) (hS : 0 < S) (_hM0 : 0 ≤ M)
    (hD : 0 < Delta) (hquarter : S ^ 4 ≤ N)
    (hM : M ≤ 64 * AA) (hthreshold : AA ^ 2 ≤ 34 ^ 2 * N * Delta) :
    S + M / (S * Real.sqrt Delta) ≤ 2177 * (Real.sqrt N / S) := by
  have ht := table_absorbed N S hN.le hS hquarter
  have hNs := Real.sq_sqrt hN.le
  have hDs := Real.sq_sqrt hD.le
  have hprod : AA ≤ 34 * Real.sqrt N * Real.sqrt Delta := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg N) (Real.sqrt_nonneg Delta)]
  have hden : 0 < S * Real.sqrt Delta := mul_pos hS (Real.sqrt_pos.mpr hD)
  have hcost : M / (S * Real.sqrt Delta) ≤ 2176 * (Real.sqrt N / S) := by
    apply (div_le_iff₀ hden).mpr
    have heq : 2176 * (Real.sqrt N / S) * (S * Real.sqrt Delta) =
        2176 * Real.sqrt N * Real.sqrt Delta := by field_simp
    rw [heq]
    nlinarith
  linarith

/-- Small candidate cores are explicitly enumerated within the same target
bound. This covers candidates with population below the global table budget. -/
theorem enumeration_runtime_bound (N S M : ℝ) (hN : 0 ≤ N) (hS : 0 < S)
    (hquarter : S ^ 4 ≤ N) (hM : M ≤ S) : M ≤ Real.sqrt N / S :=
  hM.trans (table_absorbed N S hN hS hquarter)


inductive CandidateAction where
  | enumerate
  | skip
  | dense
  deriving DecidableEq

/-- The actual core dispatch includes the small-population enumeration and
oversized-threshold skip cases from the manuscript. -/
def candidateAction (S M Delta : ℕ) : CandidateAction :=
  if M ≤ S then .enumerate else if M ≤ Delta then .skip else .dense

theorem dense_action_legal (AA N S M : ℕ) (hA : 0 < AA) (hN : 0 < N)
    (hS : 1 ≤ S) (hbranch : H * N < AA * S) (hM : M < 64 * AA)
    (hact : candidateAction S M (threshold AA N) = .dense) :
    1 ≤ S ∧ S ≤ M ∧ 0 < threshold AA N ∧ threshold AA N < M ∧
      M ≤ S * threshold AA N := by
  by_cases hsmall : M ≤ S
  · simp [candidateAction, hsmall] at hact
  · by_cases hskip : M ≤ threshold AA N
    · simp [candidateAction, hsmall, hskip] at hact
    · exact ⟨hS, by omega, threshold_pos AA N hA hN, by omega,
        (dense_budget AA N S M hA hN hbranch hM).le⟩

theorem promised_action_not_skip (AA N S M F : ℕ) (hN : 0 < N)
    (hF : AA ^ 2 < 34 ^ 2 * N * F) (hFM : F < M) :
    candidateAction S M (threshold AA N) ≠ .skip := by
  have hd := promised_core_not_skipped AA N F M hN hF hFM
  have hn : ¬M ≤ threshold AA N := by omega
  by_cases hs : M ≤ S <;> simp [candidateAction, hs, hn]

end PESS.StabilityBranchBudget
