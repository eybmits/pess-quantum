import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact arithmetic behind the small root used in the QRACM-free note. -/
namespace PESSRates

set_option exponentiation.threshold 5000
set_option maxRecDepth 20000

noncomputable def entropy (p : ℝ) := Real.binEntropy p / Real.log 2
noncomputable def totalRate (p : ℝ) := (1 - entropy p) / (3 - 2*entropy p - 2*p)
noncomputable def runRate (p : ℝ) := entropy p / (3 - 2*entropy p - 2*p)

/-- Convert an integer power-product certificate into an inequality of real logs. -/
private theorem cert {u v w z i j k l : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (_hz : 0 < z)
    (cert : u^i * v^j * w^k < z^l) :
    (i:ℝ)*Real.log u + j*Real.log v + k*Real.log w < l*Real.log z := by
  have h : (u:ℝ)^i * (v:ℝ)^j * (w:ℝ)^k < (z:ℝ)^l := by exact_mod_cast cert
  have H := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (x := (u:ℝ)^i * (v:ℝ)^j) (by positivity) (by positivity),
    Real.log_mul (x := (u:ℝ)^i) (by positivity) (by positivity)] at H
  simpa only [Real.log_pow] using H

private theorem cert2 {u v w i j k : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (c : u^i < v^j * w^k) :
    (i:ℝ)*Real.log u < j*Real.log v + k*Real.log w := by
  have h : (u:ℝ)^i < (v:ℝ)^j * (w:ℝ)^k := by exact_mod_cast c
  have H := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (x := (v:ℝ)^j) (by positivity) (by positivity)] at H
  simpa only [Real.log_pow] using H

private theorem log_entropy (a c b : ℕ) (ha : 0 < a) (hc : 0 < c) (h : a+c=b) :
    (b:ℝ)*Real.binEntropy ((a:ℝ)/b) =
      (b:ℝ)*Real.log b - a*Real.log a - c*Real.log c := by
  have hb : 0 < b := by omega
  have h' : (a:ℝ)+(c:ℝ)=(b:ℝ) := by exact_mod_cast h
  have hd : 1-(a:ℝ)/b = (c:ℝ)/b := by
    apply (eq_div_iff (by positivity)).2
    field_simp
    linarith
  rw [Real.binEntropy, hd, Real.log_inv, Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  field_simp
  linear_combination (Real.log b) * h'

private theorem bracket_upper :
    Real.log 2 / 2 < Real.binEntropy (192/1745) := by
  have h := cert (u:=2) (v:=192) (w:=1553) (z:=1745)
    (i:=1745) (j:=384) (k:=3106) (l:=3490)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e := log_entropy 192 1553 1745 (by decide) (by decide) (by decide)
  norm_num1 at h e
  linarith

/-- Existence and uniqueness of the smaller entropy root, and its two rounded rates. -/
theorem short_circuit_rates :
    ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ entropy p = 1/2 ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 1/2 → entropy r = 1/2 → r = p) ∧
      totalRate p = runRate p ∧ totalRate p < 280908/1000000 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨p,hp,hval⟩ := intermediate_value_Icc (f := Real.binEntropy)
    (show (0:ℝ) ≤ 192/1745 by norm_num) Real.binEntropy_continuous.continuousOn
    (show Real.log 2/2 ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy (192/1745))
      from ⟨by rw [Real.binEntropy_zero]; positivity, bracket_upper.le⟩)
  obtain ⟨hp0,hp1⟩ := hp
  have pos : 0 < p := by
    rcases hp0.eq_or_lt with h|h
    · rw [← h, Real.binEntropy_zero] at hval
      linarith
    · exact h
  have he : entropy p = 1/2 := by unfold entropy; rw [hval]; field_simp
  refine ⟨p,pos,by linarith,he,?_,?_,?_⟩
  · intro r hr0 hr1 hr
    have hsame : Real.binEntropy r = Real.binEntropy p := by
      unfold entropy at hr he
      exact (div_left_inj' hlog.ne').mp (hr.trans he.symm)
    apply Real.binEntropy_strictMonoOn.injOn _ _ hsame
    · refine ⟨hr0,?_⟩
      linarith
    · exact ⟨pos.le, by linarith⟩
  · unfold totalRate runRate
    rw [he]
    norm_num
  · unfold totalRate
    rw [he]
    apply (div_lt_iff₀ (by linarith)).2
    linarith

/-- The concrete 1/250 point has total exponent below .33 and uninterrupted
run exponent below 1/75. This is an assertion about the rate formula. -/
theorem short_run_point : let p : ℝ := 1/250
    0 < entropy p ∧ entropy p < 1/2 ∧ totalRate p < 33/100 ∧ runRate p < 1/75 := by
  dsimp only
  have L := cert (u:=2) (v:=249) (w:=1) (z:=250)
    (i:=75) (j:=1992) (k:=0) (l:=2000)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have U := cert2 (u:=250) (v:=2) (w:=249) (i:=500) (j:=19) (k:=498)
    (by decide) (by decide) (by decide) (by decide)
  have H := log_entropy 1 249 250 (by decide) (by decide) (by decide)
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num1 at L U H
  rw [Real.log_one] at H
  have lo : (3:ℝ)/80 < entropy (1/250) := by
    apply (lt_div_iff₀ pos).2
    linarith
  have hi : entropy (1/250) < (19:ℝ)/500 := by
    apply (div_lt_iff₀ pos).2
    linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · unfold totalRate
    apply (div_lt_iff₀ (by linarith)).2
    linarith
  · unfold runRate
    apply (div_lt_iff₀ (by linarith)).2
    linarith

/-- Appendix A cost table in the manuscript. All eight rows and the strict
large-branch feasibility margin are checked using exact rational/log arithmetic. -/
theorem integer_refinement_table :
    let a : ℝ := 802/1000
    let b : ℝ := (512/1000)*a
    let t : ℝ := 2186/10000
    (∀ v ∈ [11*a/50, b*(Real.log 3/Real.log 2)/3, b*entropy (1/10),
     b*(1-entropy (1/10)), 2816/10000*a-12/1000*(2*a-1),
     a*(1-9/10*(512/1000))/2, t, (1+3*b/20-b-t)/2], v ≤ t) ∧
    0 < t+a-1-b/20 ∧ t < 7/32 := by
  have L := cert (u:=2) (v:=9) (w:=1) (z:=10)
    (i:=234) (j:=450) (k:=0) (l:=500)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have U := cert2 (u:=10) (v:=2) (w:=9) (i:=500) (j:=235) (k:=450)
    (by decide) (by decide) (by decide) (by decide)
  have H := log_entropy 1 9 10 (by decide) (by decide) (by decide)
  have M := cert2 (u:=3) (v:=2) (w:=1) (i:=100) (j:=159) (k:=0)
    (by decide) (by decide) (by decide) (by decide)
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num1 at L U H M
  rw [Real.log_one] at H
  have lo : (468:ℝ)/1000 < entropy (1/10) := by
    apply (lt_div_iff₀ pos).2
    linarith
  have hi : entropy (1/10) < (470:ℝ)/1000 := by
    apply (div_lt_iff₀ pos).2
    linarith
  have h3 : Real.log 3/Real.log 2 < 159/100 := by
    apply (div_lt_iff₀ pos).2
    linarith
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  constructor
  · repeat' apply And.intro
    all_goals linarith
  · constructor <;> norm_num

end PESSRates
