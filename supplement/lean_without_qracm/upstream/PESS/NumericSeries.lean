module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
# Executable rational approximations to pi and complex exponentials

The arithmetic expressions here are finite sums of rational numbers. Their
errors are proved against the analytic constants used by the sampler.
-/

open scoped BigOperators

namespace PESS.NumericSeries

def atanApprox (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)

theorem atan_term_bound {x : ℝ} (hx : ‖x‖ ≤ 1 / 2) (j : ℕ) :
    ‖(-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)‖ ≤
      (1 / 2 : ℝ) ^ j := by
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast]
  calc
    ‖x‖ ^ (2 * j + 1) / ↑(2 * j + 1) ≤ ‖x‖ ^ (2 * j + 1) := by
      apply div_le_self (by positivity)
      exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
    _ ≤ (1 / 2 : ℝ) ^ (2 * j + 1) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem atanApprox_error (n : ℕ) {x : ℚ} (hx : ‖(x : ℝ)‖ ≤ 1 / 2) :
    |Real.arctan (x : ℝ) - (atanApprox n x : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hs := Real.hasSum_arctan (by linarith : ‖(x : ℝ)‖ < 1)
  have hc : (atanApprox n x : ℝ) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) /
        (2 * j + 1 : ℕ) := by simp [atanApprox]
  have ht : HasSum (fun j : ℕ =>
      (-1 : ℝ) ^ (j + n) * (x : ℝ) ^ (2 * (j + n) + 1) /
        (2 * (j + n) + 1 : ℕ))
      (Real.arctan (x : ℝ) - (atanApprox n x : ℝ)) := by
    apply (hasSum_nat_add_iff (f := fun j : ℕ =>
      (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℕ)) n).2
    simpa only [hc, sub_add_cancel] using hs
  have hg := (hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ n)
  have hb := ht.norm_le_of_bounded hg (fun j => by
    rw [← pow_add, Nat.add_comm n j]
    exact atan_term_bound hx (j + n))
  norm_num only [Real.norm_eq_abs, sub_half, inv_div, one_div, inv_inv] at hb
  linarith

/-- Machin's identity turns two geometrically convergent rational sums into pi. -/
def piApprox (n : ℕ) : ℚ := 16 * atanApprox n (1 / 5) - 4 * atanApprox n (1 / 239)

theorem piApprox_error (n : ℕ) :
    |Real.pi - (piApprox n : ℝ)| ≤ 40 * (1 / 2 : ℝ) ^ n := by
  have h₅ := atanApprox_error n (x := 1 / 5) (by norm_num)
  have h₂₃₉ := atanApprox_error n (x := 1 / 239) (by norm_num)
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have he : Real.pi - (piApprox n : ℝ) =
      16 * (Real.arctan (1 / 5) - (atanApprox n (1 / 5) : ℝ)) -
      4 * (Real.arctan (1 / 239) - (atanApprox n (1 / 239) : ℝ)) := by
    push_cast [piApprox]
    simp only [one_div] at *
    linarith
  rw [he]
  calc
    _ ≤ |16 * (Real.arctan (1 / 5) - (atanApprox n (1 / 5) : ℝ))| +
        |4 * (Real.arctan (1 / 239) - (atanApprox n (1 / 239) : ℝ))| := abs_sub _ _
    _ ≤ 16 * (2 * (1 / 2 : ℝ) ^ n) + 4 * (2 * (1 / 2 : ℝ) ^ n) := by
      simp only [abs_mul]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 16),
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      push_cast at h₅ h₂₃₉
      gcongr
    _ = _ := by ring

theorem piApprox_precision (p : ℕ) :
    |Real.pi - (piApprox (p + 6) : ℝ)| ≤ (1 / 2 : ℝ) ^ p := by
  have h := piApprox_error (p + 6)
  rw [pow_add] at h
  have hp : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
  norm_num at h
  linarith

/-- Taylor polynomial, evaluated by exact rational complex arithmetic later. -/
noncomputable def expApprox (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, z ^ j / j.factorial

theorem expApprox_error {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {n : ℕ} (hn : 0 < n) :
    ‖Complex.exp z - expApprox n z‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have h := Complex.exp_bound (by linarith : ‖z‖ ≤ 1) hn
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : (n + 1 : ℝ) / (n.factorial * n : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial * n)).2
    nlinarith
  calc
    ‖Complex.exp z - expApprox n z‖ ≤
        ‖z‖ ^ n * ((n + 1 : ℝ) / (n.factorial * n : ℝ)) := by
      simpa only [expApprox, Nat.cast_succ, div_eq_mul_inv] using h
    _ ≤ (1 / 2 : ℝ) ^ n * 2 := by gcongr
    _ = _ := by ring

end PESS.NumericSeries
