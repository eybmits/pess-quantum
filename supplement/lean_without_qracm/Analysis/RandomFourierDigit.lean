import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite Fourier estimate used in the local limit argument for random
PESS. The characteristic function is defined explicitly from the original
uniform digits. No uniformity of a sum of digits or Gaussian limit is assumed. -/
namespace PESSAnalysis.RandomFourierDigit
open Finset
open scoped BigOperators

/-- Squared modulus of the empirical characteristic function of the uniform
integer digit in the set {0,...,r−1}, at frequency s. -/
noncomputable def digitPower (r : ℕ) (s : ℝ) : ℝ :=
  ((∑ i ∈ range r, Real.cos (2 * Real.pi * s * i)) / r)^2 +
  ((∑ i ∈ range r, Real.sin (2 * Real.pi * s * i)) / r)^2

theorem difference_characteristic (r : ℕ) (s : ℝ) :
    digitPower r s = (∑ i ∈ range r, ∑ j ∈ range r,
      Real.cos (2 * Real.pi * s * ((i : ℝ)-j))) / (r : ℝ)^2 := by
  have arg (i j : ℕ) : 2*Real.pi*s*((i:ℝ)-j) = 2*Real.pi*s*i - 2*Real.pi*s*j := by ring
  simp only [arg, Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    digitPower, div_pow]
  ring

private theorem digit_moments (r : ℕ) :
    (∑ i ∈ range r, (i : ℝ))*2 = (r : ℝ)*(r-1) ∧
    (∑ i ∈ range r, (i : ℝ)^2)*6 = (r : ℝ)*(r-1)*(2*r-1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- The numerator in the variance of the difference of two independent uniform digits. -/
theorem difference_second_moment (r : ℕ) :
    6 * (∑ i ∈ range r, ∑ j ∈ range r, ((i : ℝ)-j)^2)
      = (r : ℝ)^2*((r : ℝ)^2-1) := by
  have hi := (digit_moments r).1
  have hs := (digit_moments r).2
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination (norm := ring_nf)
    2 * (r : ℝ) * hs - (6 * (∑ i ∈ range r,(i : ℝ)) + 3 * ((r : ℝ)*((r : ℝ)-1))) * hi

/-- The manuscript's pointwise trigonometric estimate, in variables that
directly occur in the characteristic function. -/
theorem digit_cos_bound (s x : ℝ) (h : |s*x| ≤ 1/2) :
    Real.cos (2*Real.pi*s*x) ≤ 1 - 8*s^2*x^2 := by
  have hp := Real.pi_pos
  have small : |Real.pi*s*x| ≤ Real.pi/2 := by
    rw [mul_assoc,abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  have hs := Real.mul_abs_le_abs_sin small
  rw [mul_assoc, abs_mul, abs_of_pos hp] at hs
  have hs' : 2*|s*x| ≤ |Real.sin (Real.pi*s*x)| := by
    calc 2*|s*x| = (2 / Real.pi) * (Real.pi * |s*x|) := by field_simp
         _ ≤ _ := by simpa only [mul_assoc Real.pi s x] using hs
  have sq := mul_self_le_mul_self (show 0 ≤ 2*|s*x| by positivity) hs'
  have ab := sq_abs (s*x)
  have ab' := sq_abs (Real.sin (Real.pi*s*x))
  rw [show 2*Real.pi*s*x = 2*(Real.pi*s*x) by ring, Real.cos_two_mul']
  nlinarith [sq, ab, ab', Real.sin_sq_add_cos_sq (Real.pi*s*x)]

/-- The central Gaussian domination from Appendix B, stated for the squared
modulus. The estimate is uniform in the alphabet size r ≥ 2. -/
theorem gaussian_domination (r : ℕ) (hr : 2 ≤ r) (s : ℝ) (hs : |s| ≤ 1/(2*r)) :
    digitPower r s ≤ Real.exp (-((r : ℝ)^2*s^2)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0 : ℝ) < r := by linarith
  have hd (i j : ℕ) (hi : i ∈ range r) (hj : j ∈ range r) :
      |s*((i : ℝ)-j)| ≤ 1/2 := by
    have hi' : (i : ℝ) < r := by exact_mod_cast Finset.mem_range.mp hi
    have hj' : (j : ℝ) < r := by exact_mod_cast Finset.mem_range.mp hj
    have ij : |(i : ℝ)-j| ≤ r := abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ i by positivity], by linarith [show (0 : ℝ) ≤ j by positivity]⟩
    rw [abs_mul]
    calc |s| * |(i : ℝ)-j| ≤ 1/(2*r)*r := mul_le_mul hs ij (abs_nonneg _) (by positivity)
         _ = 1/2 := by field_simp
  have hsum := Finset.sum_le_sum (s := range r) fun (i : ℕ) hi =>
    Finset.sum_le_sum (s := range r) fun (j : ℕ) hj => digit_cos_bound s ((i : ℝ)-j) (hd i j hi hj)
  rw [difference_characteristic]
  apply le_trans _ (Real.add_one_le_exp (-((r : ℝ)^2*s^2)))
  apply (div_le_iff₀ (by positivity)).2
  refine hsum.trans ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hv := difference_second_moment r
  have h4 : 4 ≤ (r : ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg s) (mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr h4)),
    congrArg (fun t : ℝ => (4/3)*s^2*t) hv]


/-- Uniform quadratic approximation of the squared characteristic function.
The remainder is explicitly fourth order in frequency times alphabet size.
This identifies the coefficient in the local Gaussian, in addition to the
one-sided envelope above. -/
theorem centered_quadratic (r : ℕ) (hr : 0 < r) (s : ℝ)
    (hs : |2*Real.pi*s| * r ≤ 1) :
    0 ≤ digitPower r s - (1 - (2*Real.pi*s)^2*((r : ℝ)^2-1)/12) ∧
    digitPower r s - (1 - (2*Real.pi*s)^2*((r : ℝ)^2-1)/12)
      ≤ (|2*Real.pi*s| * r)^4*(5/96) := by
  let k : ℝ := 2*Real.pi*s
  let E : ℝ := (|k| * r)^4*(5/96)
  let quad := fun (i j : ℕ) => 1 - (k^2/2)*((i : ℝ)-j)^2
  let osc := fun (i j : ℕ) => Real.cos (k*((i : ℝ)-j))
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hbase : ∀ i j, quad i j ≤ osc i j := by
    intro i j
    dsimp only [quad,osc]
    calc 1 - k^2/2*((i : ℝ)-j)^2 = 1 - (k*((i : ℝ)-j))^2/2 := by ring
         _ ≤ _ := Real.one_sub_sq_div_two_le_cos
  have hu (i j : ℕ) (hi : i ∈ range r) (hj : j ∈ range r) : osc i j ≤ quad i j + E := by
    have hi' : (i : ℝ) < r := by exact_mod_cast Finset.mem_range.mp hi
    have hj' : (j : ℝ) < r := by exact_mod_cast Finset.mem_range.mp hj
    have hd : |(i : ℝ)-j| ≤ r := abs_le.mpr
      ⟨by linarith [show (0 : ℝ) ≤ i by positivity], by linarith [show (0 : ℝ) ≤ j by positivity]⟩
    have hx : |k*((i : ℝ)-j)| ≤ |k| * r := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    have hcos := (le_abs_self _).trans (Real.cos_bound (hx.trans hs))
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hx 4
    dsimp [osc,quad,E]
    nlinarith [hcos, hpow]
  have hlow := Finset.sum_le_sum (s := range r) fun i _ =>
    Finset.sum_le_sum (s := range r) fun j _ => hbase i j
  have hhigh := Finset.sum_le_sum (s := range r) fun i hi =>
    Finset.sum_le_sum (s := range r) fun j hj => hu i j hi hj
  have baseVal : (∑ i ∈ range r, ∑ j ∈ range r, quad i j) =
      (1-k^2*((r : ℝ)^2-1)/12)*(r : ℝ)^2 := by
    dsimp only [quad]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    linear_combination (norm := ring_nf) -k^2 / 12 * difference_second_moment r
  have highVal : (∑ i ∈ range r, ∑ j ∈ range r, (quad i j + E)) =
      (∑ i ∈ range r, ∑ j ∈ range r, quad i j) + (r : ℝ)^2*E := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  rw [baseVal] at hlow
  rw [highVal,baseVal] at hhigh
  rw [difference_characteristic]
  change 0 ≤ (∑ i ∈ range r, ∑ j ∈ range r, osc i j)/(r : ℝ)^2 -
    (1-k^2*((r : ℝ)^2-1)/12) ∧ _ ≤ E
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr hlow)
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hhigh]


/-- Quantified central expansion of the log squared characteristic function.
This is a relative-error estimate on its exponential, uniform in r. -/
theorem log_quadratic_error (r : ℕ) (hr : 0 < r) (s : ℝ)
    (hs : |2*Real.pi*s| * r ≤ 1) :
    |Real.log (digitPower r s)+(2*Real.pi*s)^2*((r : ℝ)^2-1)/12|
      ≤ (|2*Real.pi*s| * r)^4 := by
  let k := 2*Real.pi*s
  let X := |k| * r
  let A := k^2*((r : ℝ)^2-1)/12
  let D := digitPower r s
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0 ≤ X := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hx' : X ≤ 1 := hs
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ (r : ℝ)^2-1 by nlinarith)]
  have hsq : X^2 = k^2*(r:ℝ)^2 := by simp only [X,mul_pow,sq_abs]
  have hA' : A ≤ X^2/12 := by dsimp only [A]; nlinarith [sq_nonneg k,hsq]
  have ha : A ≤ 1/12 := by nlinarith [sq_nonneg (1-X), mul_self_le_mul_self hx hx']
  have hD := centered_quadratic r hr s hs
  change 0 ≤ D-(1-A) ∧ D-(1-A) ≤ X^4*(5/96) at hD
  have hDpos : 0 < D := by linarith [hD.1]
  have hb : 0 < 1-A := by linarith
  have hlog := (Real.one_sub_inv_le_log_of_pos hb).trans (Real.log_le_log hb (by linarith [hD.1] : 1-A ≤ D))
  have hE : 2*A^2 ≤ X^4 := by
    have h := mul_self_le_mul_self hA hA'
    nlinarith [h, sq_nonneg (X^2)]
  change |Real.log D+A| ≤ X^4
  apply abs_le.mpr
  constructor
  · have hlow : -A-2*A^2 ≤ 1-(1-A)⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_sub_iff_add_le).mpr
      apply (le_sub_iff_add_le').mp
      apply (div_le_iff₀ hb).mpr
      nlinarith [mul_nonneg (sq_nonneg A) (show 0 ≤ 1-2*A by linarith)]
    linarith
  · linarith [Real.log_le_sub_one_of_pos hDpos,hD.2,sq_nonneg (X^2)]

/-- The full finite product in the central-box expansion, before specializing
the frequencies to dot products with one or two ternary rows. -/
theorem product_log_quadratic {ι : Type*} (S : Finset ι) (r : ℕ) (hr : 0 < r)
    (s : ι → ℝ) (hs : ∀ i ∈ S, |2*Real.pi*s i| * r ≤ 1) :
    |(∑ i ∈ S, Real.log (digitPower r (s i))) +
        ∑ i ∈ S, (2*Real.pi*s i)^2*((r : ℝ)^2-1)/12|
      ≤ ∑ i ∈ S, (|2*Real.pi*s i| * r)^4 := by
  rw [← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi =>
    log_quadratic_error r hr (s i) (hs i hi)

/-- Geometric-series bound valid away from the centre, with the removable
singular cases retained as a denominator-free inequality. -/
theorem geometric_bound (r : ℕ) (hr : 0 < r) (s : ℝ) :
    digitPower r s * (r : ℝ)^2 * (Real.sin (Real.pi*s))^2 ≤ 1 := by
  let a : ℝ := 2*Real.pi*s
  let z := Complex.exp ((a : ℂ)*Complex.I)
  have hz (i : ℕ) : z^i = Complex.exp (((a*i : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hn : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _
  let S : ℂ := ∑ i ∈ range r, z^i
  have hS : ‖S‖^2 = digitPower r s*(r : ℝ)^2 := by
    have hp : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum]
    simp only [hz, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, digitPower, a]
    field_simp
  have hgeom : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, show S*(z-1) = z^r-1 by exact geom_sum_mul z r]
    calc ‖z^r-1‖ ≤ ‖z^r‖+‖(1 : ℂ)‖ := norm_sub_le _ _
         _ = 2 := by simp [hn]; norm_num
  have hdist : ‖z-1‖ = 2*|Real.sin (Real.pi*s)| := by
    change ‖Complex.exp ((a:ℂ)*Complex.I)-1‖ = _
    rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show a/2 = Real.pi*s by dsimp [a]; ring]
    norm_num
  rw [hdist] at hgeom
  have hsq := mul_self_le_mul_self (show 0 ≤ ‖S‖ * (2*|Real.sin (Real.pi*s)|) by positivity) hgeom
  rw [← hS]
  nlinarith [sq_abs (Real.sin (Real.pi*s)),
    congrArg (fun t : ℝ => ‖S‖^2*t) (sq_abs (Real.sin (Real.pi*s)))]

/-- Away from zero, the squared characteristic function is controlled by the
inverse square of the frequency times alphabet size. -/
theorem outer_power_bound (r : ℕ) (hr : 0 < r) (s : ℝ) (h : |s| ≤ 1/2) (hs : s ≠ 0) :
    digitPower r s ≤ 1 / (2*(r : ℝ)*|s|)^2 := by
  have ha : |Real.pi*s| ≤ Real.pi/2 := by rw [abs_mul,abs_of_pos Real.pi_pos]; linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hl := Real.mul_abs_le_abs_sin ha
  rw [abs_mul,abs_of_pos Real.pi_pos] at hl
  have hl' : 2*|s| ≤ |Real.sin (Real.pi*s)| := by
    calc 2*|s| = (2/Real.pi)*(Real.pi*|s|) := by field_simp
         _ ≤ _ := hl
  have hh := pow_le_pow_left₀ (show 0 ≤ 2*|s| by positivity) hl' 2
  rw [sq_abs] at hh
  have non : 0 ≤ digitPower r s*(r : ℝ)^2 := by dsimp [digitPower]; positivity
  have hs' : 0 < |s| := abs_pos.mpr hs
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  apply (le_div_iff₀ (by positivity)).mpr
  calc digitPower r s * (2 * (r : ℝ) * |s|)^2 =
       (digitPower r s*(r : ℝ)^2)*(2*|s|)^2 := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hh non).trans (geometric_bound r hr s)

/-- The second outer estimate, uniform all the way down to the edge of the
central interval. Together with the inverse-square bound it yields the exact
two pointwise off-centre bounds of the manuscript. -/
theorem outer_uniform_gap (r : ℕ) (hr : 2 ≤ r) (s : ℝ)
    (hl : 1/(2*r) ≤ |s|) (hu : |s| ≤ 1/2) : digitPower r s ≤ 1/2 := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  let t : ℝ := 2/r
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := by dsimp [t]; apply (div_le_iff₀ rp).mpr; linarith
  have hp := Real.pi_pos
  have hpi : Real.pi/4 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hh := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, hp.le⟩ hpi (sub_nonneg.mpr ht') ht
    (show 1-t+t=1 by ring)
  simp only [Real.sin_zero,smul_eq_mul,mul_zero,zero_add,Real.sin_pi_div_four] at hh
  have htarg : t*(Real.pi/4) = Real.pi/(2*r) := by dsimp [t]; ring
  rw [htarg] at hh
  have ha : Real.pi/(2*r) ≤ Real.pi*|s| := by
    convert mul_le_mul_of_nonneg_left hl hp.le using 1; ring
  have hb : Real.pi*|s| ≤ Real.pi/2 := by linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hm := Real.strictMonoOn_sin.monotoneOn (show Real.pi/(2*r) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [show 0 ≤ Real.pi/(2*r) by positivity], ha.trans hb⟩)
    (show Real.pi*|s| ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [show 0 ≤ Real.pi*|s| by positivity], hb⟩) ha
  have hrewrite : |Real.sin (Real.pi*s)| = Real.sin (Real.pi*|s|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi,abs_mul,abs_of_pos hp]
    rw [abs_mul,abs_of_pos hp]; linarith
  have hx : Real.sqrt 2 ≤ (r:ℝ)*|Real.sin (Real.pi*s)| := by
    rw [hrewrite]
    calc Real.sqrt 2 = (r : ℝ)*(t*(Real.sqrt 2/2)) := by dsimp [t]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans hm) rp.le
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt (by norm_num),mul_pow,sq_abs] at hs
  have hd : 0 ≤ digitPower r s := by dsimp [digitPower]; positivity
  have hg := geometric_bound r (by omega) s
  linarith [mul_le_mul_of_nonneg_left hs hd]

end PESSAnalysis.RandomFourierDigit
