import Analysis.RandomFourierDigit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Explicit one-dimensional frequency integrals for the tails in the random-input local limit proof. -/
namespace PESSAnalysis.RandomFourierDigit
open Finset
open scoped BigOperators

/-- Exact finite integrated tail estimate. Its 1/r factor is essential since
the modulus in the PESS application grows exponentially. The positive tail
is stated on the half-period and the negative tail follows by symmetry. -/
theorem outer_integral (r : ℕ) (hr : 2 ≤ r) (m : ℕ) :
    (∫ s in (1/(2*r) : ℝ)..1/2, (digitPower r s)^(m+1)) ≤ (1/2 : ℝ)^m/(2*r) := by
  let a : ℝ := 1/(2*r)
  let K : ℝ := (1/2 : ℝ)^m/(2*r)^2
  have rp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have ap : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ 1/2 := by dsimp [a]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hnz : 0 ∉ Set.uIcc a (1/2 : ℝ) := by rw [Set.uIcc_of_le hab]; exact fun h => (not_lt_of_ge h.1) ap
  have hcont : Continuous (fun s => digitPower r s) := by dsimp [digitPower]; fun_prop
  have gint : IntervalIntegrable (fun s => K*s^(-2 : ℤ)) MeasureTheory.volume a (1/2) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply continuousOn_id.zpow₀
    intro x hx
    exact Or.inl (by rintro rfl; exact hnz hx)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    ((hcont.pow (m+1)).intervalIntegrable _ _) gint (fun s hs => by
      have hsp := lt_of_lt_of_le ap hs.1
      have hv := outer_power_bound r (by omega) s (by rw [abs_of_pos hsp]; exact hs.2) hsp.ne'
      have hgap := outer_uniform_gap r hr s (by rw [abs_of_pos hsp]; exact hs.1) (by rw [abs_of_pos hsp]; exact hs.2)
      have hd : 0 ≤ digitPower r s := by dsimp [digitPower]; positivity
      rw [pow_succ]
      calc (digitPower r s)^m*digitPower r s ≤ (1/2 : ℝ)^m*(1/(2*r*|s|)^2) :=
             mul_le_mul (pow_le_pow_left₀ hd hgap _) hv hd (by positivity)
           _ = K*s^(-2:ℤ) := by rw [abs_of_pos hsp]; dsimp [K]; norm_num [zpow_neg, mul_pow]; ring)
  change (∫ s in a..(1/2 : ℝ), (digitPower r s)^(m+1)) ≤ _
  apply h.trans
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num,hnz⟩)]
  norm_num
  dsimp [K,a]
  field_simp
  nlinarith [show 0 ≤ (2:ℝ)^m by positivity]

/-- Positive-frequency inner tail outside the central box. A linear
exponential majorant gives an explicit integral for every finite cutoff. -/
theorem inner_integral (r : ℕ) (hr : 2 ≤ r) (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t)
    (hta : t ≤ 1/(2*r)) :
    (∫ s in t..(1/(2*r) : ℝ), (digitPower r s)^m)
      ≤ Real.exp (-(m : ℝ)*(r : ℝ)^2*t^2) / ((m : ℝ)*(r : ℝ)^2*t) := by
  let a : ℝ := 1/(2*r)
  let k : ℝ := (m : ℝ)*(r : ℝ)^2*t
  have rp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have kp : 0 < k := by dsimp [k]; positivity
  have hcont : Continuous (fun s => digitPower r s) := by dsimp [digitPower]; fun_prop
  have he : Continuous (fun s : ℝ => Real.exp (-k*s)) := by fun_prop
  have bnd := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hta
    ((hcont.pow m).intervalIntegrable _ _) (he.intervalIntegrable _ _) (fun s hs => by
      have sp : 0 < s := ht.trans_le hs.1
      have hh := gaussian_domination r hr s (by rw [abs_of_pos sp]; exact hs.2)
      have hd : 0 ≤ digitPower r s := by dsimp [digitPower]; positivity
      calc (digitPower r s)^m ≤ Real.exp (-((r : ℝ)^2*s^2))^m := pow_le_pow_left₀ hd hh _
           _ = Real.exp ((m : ℝ)*(-((r : ℝ)^2*s^2))) := (Real.exp_nat_mul _ _).symm
           _ ≤ Real.exp (-k*s) := by
             apply Real.exp_le_exp.mpr
             dsimp only [k]
             nlinarith [mul_nonneg (show 0 ≤ (m : ℝ)*(r:ℝ)^2*s by positivity) (sub_nonneg.mpr hs.1)])
  apply bnd.trans
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr kp.ne'),integral_exp]
  change (-k)⁻¹*(Real.exp (-k*a)-Real.exp (-k*t)) ≤ _
  have ha : -(m : ℝ)*(r : ℝ)^2*t^2 = -k*t := by dsimp [k]; ring
  rw [ha]
  change _ ≤ Real.exp (-k*t)/k
  rw [inv_neg,neg_mul,← mul_neg,neg_sub,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (inv_nonneg.mpr kp.le)

/-- Whole positive tail outside a central-box half-width t. The bound is
finite and uniform even when the digit alphabet grows with sample size. -/
theorem tail_integral (r : ℕ) (hr : 2 ≤ r) (m : ℕ) (t : ℝ) (ht : 0 < t) (hta : t ≤ 1/(2*r)) :
    (∫ s in t..(1/2 : ℝ), (digitPower r s)^(m+1)) ≤
      Real.exp (-(m+1 : ℝ)*(r : ℝ)^2*t^2) / ((m+1 : ℝ)*(r : ℝ)^2*t)
        + (1/2 : ℝ)^m/(2*r) := by
  have hc : Continuous (fun s => (digitPower r s)^(m+1)) := by dsimp [digitPower]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable t (1/(2*r))) (hc.intervalIntegrable (1/(2*r)) (1/2))]
  simpa only [Nat.cast_add,Nat.cast_one] using
    add_le_add (inner_integral r hr (m+1) (by omega) t ht hta) (outer_integral r hr m)

/-- Evenness transfers the positive-frequency estimate to the other half of
the Fourier-inversion period. -/
theorem negative_tail_eq (r m : ℕ) (t : ℝ) :
    (∫ s in -(1/2 : ℝ).. -t, (digitPower r s)^m) =
      ∫ s in t..(1/2 : ℝ), (digitPower r s)^m := by
  rw [← intervalIntegral.integral_comp_neg (fun s => (digitPower r s)^m)]
  apply intervalIntegral.integral_congr
  intro s _
  change (digitPower r (-s))^m = (digitPower r s)^m
  congr 1
  simp [digitPower, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_div]

end PESSAnalysis.RandomFourierDigit
