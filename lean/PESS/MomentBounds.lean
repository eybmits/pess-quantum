import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite algebra behind the repeated-value collision estimate

The inclusion probabilities below are explicit real products of falling-factorial
ratios. Their inequalities are proved unconditionally on the displayed range.
The identification of these products with probabilities of a uniformly sampled
subset, and the exact combinatorial second-moment identity, are NOT proved in
this file. The final bounds deliberately expose the latter as hypotheses.
No quantum algorithm, spectral gap, memory operation, or runtime is formalized.
-/

namespace PESS
namespace MomentBounds

noncomputable section

/-- Algebraic two-position inclusion ratio `(r)_2 / (B)_2`. -/
def inclusion2 (B r : ℝ) : ℝ := r / B * ((r - 1) / (B - 1))

/-- Algebraic three-position inclusion ratio `(r)_3 / (B)_3`. -/
def inclusion3 (B r : ℝ) : ℝ := inclusion2 B r * ((r - 2) / (B - 2))

/-- Algebraic four-position inclusion ratio `(r)_4 / (B)_4`. -/
def inclusion4 (B r : ℝ) : ℝ := inclusion3 B r * ((r - 3) / (B - 3))

theorem inclusion2_as_falling_ratio (B r : ℝ) :
    inclusion2 B r = (r * (r - 1)) / (B * (B - 1)) := by
  simp only [inclusion2, div_mul_div_comm]

theorem inclusion3_as_falling_ratio (B r : ℝ) :
    inclusion3 B r = (r * (r - 1) * (r - 2)) /
      (B * (B - 1) * (B - 2)) := by
  simp only [inclusion3, inclusion2, div_mul_div_comm]

theorem inclusion4_as_falling_ratio (B r : ℝ) :
    inclusion4 B r = (r * (r - 1) * (r - 2) * (r - 3)) /
      (B * (B - 1) * (B - 2) * (B - 3)) := by
  simp only [inclusion4, inclusion3, inclusion2, div_mul_div_comm]

theorem inclusion2_nonneg (B r : ℝ) (hB : 4 ≤ B) (hr : 2 ≤ r) :
    0 ≤ inclusion2 B r := by
  unfold inclusion2
  apply mul_nonneg
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg (by linarith) (by linarith)

/-- The overlap term uses at most `r / B` times the pair inclusion ratio. -/
theorem inclusion3_le_scaled_inclusion2 (B r : ℝ)
    (hB : 4 ≤ B) (hr : 2 ≤ r) (hrB : r ≤ B) :
    inclusion3 B r ≤ (r / B) * inclusion2 B r := by
  have hBpos : 0 < B := by linarith
  have hBm2 : 0 < B - 2 := by linarith
  have hratio : (r - 2) / (B - 2) ≤ r / B := by
    apply (div_le_div_iff₀ hBm2 hBpos).2
    nlinarith
  unfold inclusion3
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hratio (inclusion2_nonneg B r hB hr)

/-- Disjoint pair-inclusion events are negatively correlated, at the level of
their explicit real ratios. The identification with events is external. -/
theorem inclusion4_le_inclusion2_sq (B r : ℝ)
    (hB : 4 ≤ B) (hr : 3 ≤ r) (hrB : r ≤ B) :
    inclusion4 B r ≤ (inclusion2 B r) ^ 2 := by
  have hBpos : 0 < B := by linarith
  have hBm1 : 0 < B - 1 := by linarith
  have hBm2 : 0 < B - 2 := by linarith
  have hBm3 : 0 < B - 3 := by linarith
  have hratio2 : (r - 2) / (B - 2) ≤ r / B := by
    apply (div_le_div_iff₀ hBm2 hBpos).2
    nlinarith
  have hratio3 : (r - 3) / (B - 3) ≤ (r - 1) / (B - 1) := by
    apply (div_le_div_iff₀ hBm3 hBm1).2
    nlinarith
  have hprod : ((r - 2) / (B - 2)) * ((r - 3) / (B - 3)) ≤
      r / B * ((r - 1) / (B - 1)) := by
    exact mul_le_mul hratio2 hratio3
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
  have hscaled := mul_le_mul_of_nonneg_left hprod
    (inclusion2_nonneg B r hB (by linarith))
  simpa only [inclusion4, inclusion3, inclusion2, pow_two, mul_assoc] using hscaled

theorem inclusion3_at_two (B : ℝ) : inclusion3 B 2 = 0 := by
  simp [inclusion3]

theorem inclusion4_at_two (B : ℝ) : inclusion4 B 2 = 0 := by
  simp [inclusion4, inclusion3]

theorem inclusion4_at_three (B : ℝ) : inclusion4 B 3 = 0 := by
  simp [inclusion4]

/-- The two-position sample boundary case omitted by the preceding `r ≥ 3`
theorem also satisfies the negative-correlation inequality. -/
theorem inclusion4_at_two_le_inclusion2_sq (B : ℝ) :
    inclusion4 B 2 ≤ (inclusion2 B 2) ^ 2 := by
  rw [inclusion4_at_two]
  exact sq_nonneg _

/-- Conditional algebraic moment estimate. `A` counts selected collision edges,
`D` counts ordered overlapping pairs, `p2,p3,p4` are inclusion probabilities,
and the exact second-moment identity is an explicit hypothesis. -/
theorem conditional_second_moment_bound
    (A D p2 p3 p4 q mu m2 : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (_hp2 : 0 ≤ p2)
    (hdisjoint : 0 ≤ A * (A - 1) - D)
    (hp3 : p3 ≤ q * p2) (hp4 : p4 ≤ p2 ^ 2)
    (hmu : mu = A * p2)
    (hmoment : m2 = A * p2 + D * p3 + (A * (A - 1) - D) * p4) :
    m2 ≤ mu + D * q * p2 + mu ^ 2 := by
  have hoverlap := mul_le_mul_of_nonneg_left hp3 hD
  have hdis := mul_le_mul_of_nonneg_left hp4 hdisjoint
  have hdrop : (A * (A - 1) - D) * p2 ^ 2 ≤ A ^ 2 * p2 ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg p2)
    nlinarith
  rw [hmoment, hmu]
  nlinarith only [hoverlap, hdis, hdrop]

/-- Substituting the overlap coefficient bound gives the familiar
`mu (1 + 2 h r/B) + mu^2` expression. -/
theorem conditional_second_moment_scaled
    (mu m2 overlap rho : ℝ)
    (hbound : m2 ≤ mu + overlap + mu ^ 2)
    (hoverlap : overlap ≤ 2 * rho * mu) :
    m2 ≤ mu * (1 + 2 * rho) + mu ^ 2 := by
  nlinarith

/-- Substitution of the actual repeated-group edge coefficients. The edge
enumeration and moment identity are still displayed hypotheses; the overlap
algebra is derived here rather than assumed. -/
theorem conditional_repeated_groups_moment
    (K h p2 p3 p4 q mu m2 : ℝ)
    (hK : 0 ≤ K) (hh : 2 ≤ h) (hp2 : 0 ≤ p2) (hq : 0 ≤ q)
    (hdisjoint : 0 ≤ (K * h * (h - 1) / 2) *
      (K * h * (h - 1) / 2 - 1) - K * h * (h - 1) * (h - 2))
    (hp3 : p3 ≤ q * p2) (hp4 : p4 ≤ p2 ^ 2)
    (hmu : mu = (K * h * (h - 1) / 2) * p2)
    (hmoment : m2 = (K * h * (h - 1) / 2) * p2 +
      (K * h * (h - 1) * (h - 2)) * p3 +
      ((K * h * (h - 1) / 2) * (K * h * (h - 1) / 2 - 1) -
        K * h * (h - 1) * (h - 2)) * p4) :
    m2 ≤ mu * (1 + 2 * h * q) + mu ^ 2 := by
  have hh0 : 0 ≤ h := by linarith
  have hh1 : 0 ≤ h - 1 := by linarith
  have hh2 : 0 ≤ h - 2 := by linarith
  have hA : 0 ≤ K * h * (h - 1) / 2 := by positivity
  have hD : 0 ≤ K * h * (h - 1) * (h - 2) := by positivity
  have hbound := conditional_second_moment_bound
    (K * h * (h - 1) / 2) (K * h * (h - 1) * (h - 2))
    p2 p3 p4 q mu m2 hA hD hp2 hdisjoint hp3 hp4 hmu hmoment
  have hmupos : 0 ≤ mu := by rw [hmu]; positivity
  have hqmupos : 0 ≤ q * mu := mul_nonneg hq hmupos
  have hoverlap_identity :
      (K * h * (h - 1) * (h - 2)) * q * p2 = 2 * (h - 2) * q * mu := by
    rw [hmu]
    ring
  rw [hoverlap_identity] at hbound
  nlinarith only [hbound, hqmupos]

/-- With the rounded sampling parameter, `rho = h*r/B ≤ 2` and `mu ≤ 2`
imply the explicit factor seven. All moment hypotheses remain visible. -/
theorem conditional_second_moment_le_seven_mu
    (mu m2 rho : ℝ) (hmu0 : 0 ≤ mu) (hmu2 : mu ≤ 2)
    (hrho : rho ≤ 2)
    (hbound : m2 ≤ mu * (1 + 2 * rho) + mu ^ 2) :
    m2 ≤ 7 * mu := by
  have hrho' := mul_le_mul_of_nonneg_left hrho hmu0
  have hmu' := mul_le_mul_of_nonneg_left hmu2 hmu0
  nlinarith

/-- Conditional conversion of the second-moment/Cauchy--Schwarz inequality
`mu^2 ≤ epsilon*m2` into the explicit success probability. The probabilistic
origin of that inequality is not asserted by this theorem. -/
theorem conditional_success_probability
    (R mu m2 epsilon : ℝ)
    (hR : 0 < R) (hmu : 1 / (8 * R) ≤ mu)
    (hepsilon : 0 ≤ epsilon)
    (hm2 : m2 ≤ 7 * mu)
    (hsecond_moment : mu ^ 2 ≤ epsilon * m2) :
    1 / (56 * R) ≤ epsilon := by
  have hR8 : 0 < 8 * R := by positivity
  have hR56 : 0 < 56 * R := by positivity
  have hmupos : 0 < mu := lt_of_lt_of_le (one_div_pos.mpr hR8) hmu
  have hmul := mul_le_mul_of_nonneg_left hm2 hepsilon
  have hcancel : mu * mu ≤ mu * (7 * epsilon) := by
    nlinarith
  have hmueps : mu ≤ 7 * epsilon := (mul_le_mul_left hmupos).mp hcancel
  have hmuR : 1 ≤ mu * (8 * R) := (div_le_iff₀ hR8).mp hmu
  have hscaled := mul_le_mul_of_nonneg_right hmueps (le_of_lt hR8)
  apply (div_le_iff₀ hR56).2
  nlinarith

/-- An actual finite Cauchy--Schwarz second-moment inequality, with the event
`z ≠ 0` represented by the cardinality of its support. This theorem has no
assumed moment or probability inequality. -/
theorem finite_support_second_moment {α : Type*} (s : Finset α) (z : α → ℝ) :
    (∑ x ∈ s, z x) ^ 2 ≤ (∑ x ∈ s, (z x) ^ 2) *
      ((s.filter fun x => z x ≠ 0).card : ℝ) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s z
    (fun x => if z x ≠ 0 then (1 : ℝ) else 0)
  have hprod : ∀ x, z x * (if z x ≠ 0 then (1 : ℝ) else 0) = z x := by
    intro x
    by_cases hz : z x = 0
    · simp [hz]
    · simp [hz]
  have hindicator : ∀ x,
      (if z x ≠ 0 then (1 : ℝ) else 0) ^ 2 =
        if z x ≠ 0 then (1 : ℝ) else 0 := by
    intro x
    split_ifs <;> norm_num
  simpa only [hprod, hindicator, Finset.sum_boole] using hcs

/-- The preceding theorem normalized by the sample-space cardinality. For a
nonnegative collision count, nonzero support is exactly the success event. -/
theorem finite_support_second_moment_normalized
    {α : Type*} (s : Finset α) (z : α → ℝ) :
    ((∑ x ∈ s, z x) / (s.card : ℝ)) ^ 2 ≤
      (((s.filter fun x => z x ≠ 0).card : ℝ) / (s.card : ℝ)) *
      ((∑ x ∈ s, (z x) ^ 2) / (s.card : ℝ)) := by
  classical
  rw [div_pow, div_mul_div_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg (s.card : ℝ))
  simpa only [mul_comm] using finite_support_second_moment s z

/-- The explicit `1 / (56*R)` finite success bound now follows from actual
Cauchy--Schwarz, conditional only on the stated first/second moment estimates.
No algorithmic guarantee is hidden in this theorem's conclusion. -/
theorem finite_support_success_bound
    {α : Type*} (s : Finset α) (z : α → ℝ) (R : ℝ)
    (hR : 0 < R)
    (hfirst : 1 / (8 * R) ≤ (∑ x ∈ s, z x) / (s.card : ℝ))
    (hsecond : ((∑ x ∈ s, (z x) ^ 2) / (s.card : ℝ)) ≤
      7 * ((∑ x ∈ s, z x) / (s.card : ℝ))) :
    1 / (56 * R) ≤
      (((s.filter fun x => z x ≠ 0).card : ℝ) / (s.card : ℝ)) := by
  classical
  apply conditional_success_probability R
    ((∑ x ∈ s, z x) / (s.card : ℝ))
    ((∑ x ∈ s, (z x) ^ 2) / (s.card : ℝ))
    (((s.filter fun x => z x ≠ 0).card : ℝ) / (s.card : ℝ))
  · exact hR
  · exact hfirst
  · positivity
  · exact hsecond
  · exact finite_support_second_moment_normalized s z

end
end MomentBounds
end PESS
