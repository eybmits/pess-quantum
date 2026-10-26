module

public import PESS.DenseBin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic

@[expose] public section

/-!
# Fresh attempts, stopping, and finite success amplification

`retryWeight` follows the actual control flow: attempt once, return a
verified result immediately, or start a fresh independent attempt.
It retains failure explicitly as `none`. Normalization, exact failure
probability, support preservation, and the two-thirds bound are proved.
-/

open scoped BigOperators

namespace PESS.ProbabilisticControl

open PESS.DenseBin

noncomputable section

variable {α : Type*} [Fintype α]

def retryWeight (attempt : Law (Option α)) : ℕ → Option α → ℝ
  | 0, none => 1
  | 0, some _ => 0
  | n + 1, none => attempt.weight none * retryWeight attempt n none
  | n + 1, some x => attempt.weight (some x) +
      attempt.weight none * retryWeight attempt n (some x)

theorem retryWeight_nonneg (attempt : Law (Option α)) (n : ℕ) (o : Option α) :
    0 ≤ retryWeight attempt n o := by
  induction n generalizing o with
  | zero => cases o <;> norm_num [retryWeight]
  | succ n ih =>
    cases o with
    | none => exact mul_nonneg (attempt.weight_nonneg none) (ih none)
    | some x =>
        exact add_nonneg (attempt.weight_nonneg (some x))
          (mul_nonneg (attempt.weight_nonneg none) (ih (some x)))

theorem attempt_sum_some (attempt : Law (Option α)) :
    (∑ x : α, attempt.weight (some x)) = 1 - attempt.weight none := by
  have h := attempt.weight_sum
  rw [Fintype.sum_option] at h
  linarith

theorem retryWeight_sum (attempt : Law (Option α)) (n : ℕ) :
    ∑ o : Option α, retryWeight attempt n o = 1 := by
  induction n with
  | zero => simp [Fintype.sum_option, retryWeight]
  | succ n ih =>
    rw [Fintype.sum_option] at ih ⊢
    simp only [retryWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [attempt_sum_some]
    have hmul := congrArg (fun t : ℝ => attempt.weight none * t) ih
    nlinarith

def retryLaw (attempt : Law (Option α)) (n : ℕ) : Law (Option α) where
  weight := retryWeight attempt n
  weight_nonneg := retryWeight_nonneg attempt n
  weight_sum := retryWeight_sum attempt n

theorem retry_failure (attempt : Law (Option α)) (n : ℕ) :
    (retryLaw attempt n).weight none = attempt.weight none ^ n := by
  change retryWeight attempt n none = _
  induction n with
  | zero => simp [retryWeight]
  | succ n ih => simp [retryWeight, ih, pow_succ, mul_comm]

theorem retry_success (attempt : Law (Option α)) (n : ℕ) :
    (∑ x : α, (retryLaw attempt n).weight (some x)) = 1 - attempt.weight none ^ n := by
  rw [attempt_sum_some, retry_failure]

theorem failure_le_one (attempt : Law (Option α)) : attempt.weight none ≤ 1 := by
  calc
    attempt.weight none ≤ ∑ o : Option α, attempt.weight o :=
      Finset.single_le_sum (fun o _ => attempt.weight_nonneg o) (Finset.mem_univ none)
    _ = 1 := attempt.weight_sum

/-- An elementary reciprocal bound avoids limits or an asymptotic tail argument. -/
theorem failure_power_bound {f : ℝ} (hf0 : 0 ≤ f) (n : ℕ) :
    f ^ n * (1 + n * (1 - f)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : f * (1 + ((n + 1 : ℕ) : ℝ) * (1 - f)) ≤
        1 + (n : ℝ) * (1 - f) := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg (1 - f))]
    have h := mul_le_mul_of_nonneg_left hfac (pow_nonneg hf0 n)
    rw [pow_succ]
    nlinarith

/-- At least two expected successes suffice for a conservative two-thirds guarantee. -/
theorem retry_two_thirds (attempt : Law (Option α)) (n : ℕ)
    (hbudget : 2 ≤ (n : ℝ) * (1 - attempt.weight none)) :
    (2 : ℝ) / 3 ≤ ∑ x : α, (retryLaw attempt n).weight (some x) := by
  rw [retry_success]
  have hf := failure_power_bound (attempt.weight_nonneg none) n
  have hp := pow_nonneg (attempt.weight_nonneg none) n
  nlinarith [mul_le_mul_of_nonneg_left hbudget hp]

theorem retry_256 (attempt : Law (Option α))
    (h : (1 : ℝ) / 128 ≤ ∑ x : α, attempt.weight (some x)) :
    (2 : ℝ) / 3 ≤ ∑ x : α, (retryLaw attempt 256).weight (some x) := by
  apply retry_two_thirds
  rw [attempt_sum_some] at h
  norm_num
  linarith

/-- Fresh repetition cannot introduce an invalid returned witness. -/
theorem retry_preserves_support (attempt : Law (Option α)) (valid : α → Prop)
    (hsupport : ∀ x, ¬ valid x → attempt.weight (some x) = 0) (n : ℕ) :
    ∀ x, ¬ valid x → (retryLaw attempt n).weight (some x) = 0 := by
  intro x hx
  change retryWeight attempt n (some x) = 0
  induction n with
  | zero => rfl
  | succ n ih => simp [retryWeight, hsupport x hx, ih]

end

end PESS.ProbabilisticControl
