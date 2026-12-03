module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Error accumulation in an executed sequence

An explicit recursion executes ideal and approximate operations on the same
initial state. Local approximation bounds imply a global state bound and a
Born-event probability bound. Supplying verified approximations to the PESS
loading and Fourier circuits remains a separate obligation.
-/

namespace PESS.QuantumError

variable {E : Type*} [NormedAddCommGroup E]

def execute (U : ℕ → E → E) (initial : E) : ℕ → E
  | 0 => initial
  | n + 1 => U n (execute U initial n)

theorem execute_norm (U : ℕ → E → E) (initial : E)
    (hU : ∀ n x, ‖U n x‖ = ‖x‖) (n : ℕ) :
    ‖execute U initial n‖ = ‖initial‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [execute, hU] using ih

/-- The error refers to the actual recursively computed states. -/
theorem execute_error (U V : ℕ → E → E) (initial : E) {epsilon : ℝ}
    (hinit : ‖initial‖ ≤ 1)
    (hV : ∀ n x, ‖V n x‖ = ‖x‖)
    (hU : ∀ n x y, ‖U n x - U n y‖ ≤ ‖x - y‖)
    (hstep : ∀ n x, ‖x‖ ≤ 1 → ‖U n x - V n x‖ ≤ epsilon)
    (n : ℕ) :
    ‖execute U initial n - execute V initial n‖ ≤ n * epsilon := by
  induction n with
  | zero => simp [execute]
  | succ n ih =>
    have hn : ‖execute V initial n‖ ≤ 1 := by
      rw [execute_norm V initial hV]
      exact hinit
    have hs := hstep n (execute V initial n) hn
    have hu := hU n (execute U initial n) (execute V initial n)
    calc
      ‖execute U initial (n + 1) - execute V initial (n + 1)‖ ≤
          ‖U n (execute U initial n) - U n (execute V initial n)‖ +
          ‖U n (execute V initial n) - V n (execute V initial n)‖ := by
            simp only [execute]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ n * epsilon + epsilon := add_le_add (le_trans hu ih) hs
      _ = (n + 1 : ℕ) * epsilon := by push_cast; ring

/-- Squared norms of subnormalized states are stable under norm perturbation. -/
theorem squared_norm_error {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * ‖x - y‖ := by
  have hdiff := abs_norm_sub_norm_le x y
  have hsum : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |‖x‖ ^ 2 - ‖y‖ ^ 2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hsum, mul_comm]
    _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_right hdiff hsum
    _ ≤ 2 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

variable [NormedSpace ℂ E]

noncomputable def eventProbability (project : E →L[ℂ] E) (state : E) : ℝ :=
  ‖project state‖ ^ 2

/-- Any contraction projection has the usual two-times-state-error Born bound. -/
theorem event_probability_error (project : E →L[ℂ] E)
    (hproject : ∀ x, ‖project x‖ ≤ ‖x‖) {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |eventProbability project x - eventProbability project y| ≤ 2 * ‖x - y‖ := by
  have h := squared_norm_error (le_trans (hproject x) hx) (le_trans (hproject y) hy)
  have hd : ‖project x - project y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    exact hproject (x - y)
  unfold eventProbability
  linarith

/-- Composed success loss of a finite executed approximate circuit. -/
theorem execute_probability_error (U V : ℕ → E → E) (initial : E)
    (project : E →L[ℂ] E) {epsilon : ℝ}
    (hinit : ‖initial‖ ≤ 1)
    (hUnorm : ∀ n x, ‖U n x‖ = ‖x‖)
    (hVnorm : ∀ n x, ‖V n x‖ = ‖x‖)
    (hU : ∀ n x y, ‖U n x - U n y‖ ≤ ‖x - y‖)
    (hstep : ∀ n x, ‖x‖ ≤ 1 → ‖U n x - V n x‖ ≤ epsilon)
    (hproject : ∀ x, ‖project x‖ ≤ ‖x‖) (n : ℕ) :
    |eventProbability project (execute U initial n) -
        eventProbability project (execute V initial n)| ≤ 2 * n * epsilon := by
  have hx : ‖execute U initial n‖ ≤ 1 := by rwa [execute_norm U initial hUnorm]
  have hy : ‖execute V initial n‖ ≤ 1 := by rwa [execute_norm V initial hVnorm]
  have hp := event_probability_error project hproject hx hy
  have he := execute_error U V initial hinit hVnorm hU hstep n
  linarith

end PESS.QuantumError
