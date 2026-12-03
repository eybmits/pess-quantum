module

public import PESS.GeometricEvaluation
public import PESS.RationalComplex

@[expose] public section

/-!
# Numerically stable geometric-sum evaluation

Both stored exact quantities have norm at most one. The second is the
mean of the powers, rather than their unnormalized sum. Concatenating two
segments therefore uses a convex combination, including empty segments.
-/

open scoped BigOperators

namespace PESS.NormalizedGeometric

noncomputable def mean (z : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range n, z ^ j) / n

noncomputable def specification (z : ℂ) (n : ℕ) : ℂ × ℂ := (z ^ n, mean z n)

noncomputable def combine (t : ℚ) (x y : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 * y.1, (t : ℂ) * x.2 + (1 - t) * x.1 * y.2)

theorem mean_zero (z : ℂ) : mean z 0 = 0 := by simp [mean]
theorem mean_one (z : ℂ) : mean z 1 = 1 := by simp [mean]

theorem mean_scaled (z : ℂ) (n : ℕ) :
    (n : ℂ) * mean z n = ∑ j ∈ Finset.range n, z ^ j := by
  by_cases hn : n = 0
  · subst n; simp [mean]
  · unfold mean
    field_simp

theorem mean_norm {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖mean z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp [mean]
  · have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [mean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) hz
      _ = 1 * n := by simp

theorem specification_bounded {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(specification z n).1‖ ≤ 1 ∧ ‖(specification z n).2‖ ≤ 1 := by
  exact ⟨by simpa [specification, norm_pow] using pow_le_one₀ (norm_nonneg z) hz (n := n),
    mean_norm hz n⟩

theorem ratio_bounds (n m : ℕ) :
    (0 : ℚ) ≤ n / (n + m : ℕ) ∧ (n : ℚ) / (n + m : ℕ) ≤ 1 := by
  constructor
  · positivity
  · by_cases h : n + m = 0
    · simp [h]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h : (0 : ℚ) < (n + m : ℕ))).2
      exact_mod_cast (Nat.le_add_right n m)

theorem combine_specification (z : ℂ) (n m : ℕ) :
    combine ((n : ℚ) / (n + m : ℕ)) (specification z n) (specification z m) =
      specification z (n + m) := by
  apply Prod.ext
  · simp [combine, specification, pow_add]
  · have hs := congrArg Prod.snd (GeometricEvaluation.combine_specification z n m)
    simp only [GeometricEvaluation.combine, GeometricEvaluation.specification] at hs
    by_cases hsum : n + m = 0
    · have hn : n = 0 := by omega
      have hm : m = 0 := by omega
      subst n; subst m
      simp [combine, specification, mean]
    · apply (mul_left_cancel₀ (show (n + m : ℂ) ≠ 0 by exact_mod_cast hsum))
      simp only [combine, specification, Rat.cast_div, Rat.cast_natCast, Nat.cast_add,
        Rat.cast_add]
      rw [← Nat.cast_add, mean_scaled]
      have hn := mean_scaled z n
      have hm := mean_scaled z m
      have hden : (n : ℂ) + m ≠ 0 := by exact_mod_cast hsum
      have hleft : ((n : ℂ) + m) *
          ((n : ℂ) / ((n : ℂ) + m) * mean z n +
            (1 - (n : ℂ) / ((n : ℂ) + m)) * z ^ n * mean z m) =
          (n : ℂ) * mean z n + z ^ n * ((m : ℂ) * mean z m) := by
        field_simp
        ring
      simpa only [Nat.cast_add, hleft, hn, hm] using hs

noncomputable def evaluate (z : ℂ) (n : ℕ) : ℂ × ℂ :=
  if _hn : n = 0 then (1, 0)
  else
    let h := n / 2
    let x := evaluate z h
    let doubled := combine ((h : ℚ) / (h + h : ℕ)) x x
    if n % 2 = 0 then doubled
    else combine (((h + h : ℕ) : ℚ) / (h + h + 1 : ℕ)) doubled (z, 1)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by decide)

theorem evaluate_correct (z : ℂ) (n : ℕ) : evaluate z n = specification z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [evaluate]
    split_ifs with hn heven
    · subst n; simp [specification, mean]
    · dsimp only
      rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      rw [combine_specification]
      have he : n / 2 + n / 2 = n := by omega
      rw [he]
    · dsimp only
      rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      rw [combine_specification]
      have hone : (z, (1 : ℂ)) = specification z 1 := by simp [specification, mean]
      rw [hone, combine_specification]
      have he : n / 2 + n / 2 + 1 = n := by omega
      rw [he]

end PESS.NormalizedGeometric
