module

public import Historical.BirthdayInstance

@[expose] public section

/-! The adaptive block and fixed sample budget for the many-collisions
argument. All bounds are finite and keep the overhead parameters visible. -/
namespace PESS.PaperBirthday

/-- The tried block with exponent min(h₀, ⌊log₂m⌋) contains at most m
pivots. It is either the maximum block or it contains more than m/2. -/
theorem adaptive_block (m h₀ : ℕ) (hm : 0 < m) :
    let K := 2^(min h₀ m.log2)
    K ≤ m ∧ (K = 2^h₀ ∨ m < 2*K) := by
  by_cases h : h₀ ≤ m.log2
  · simp only [min_eq_left h, true_or, and_true]
    exact (Nat.le_log2 hm.ne').mp h
  · simp only [min_eq_right (le_of_not_ge h)]
    exact ⟨Nat.log2_self_le hm.ne',Or.inr (by simpa [pow_succ,Nat.mul_comm] using
      (Nat.lt_log2_self (n:=m)))⟩

/-- Rounding the two halves loses a factor of at most four in the tier size,
including the smallest multiplicity b=2. -/
theorem half_width (b : ℕ) (hb : 2 ≤ b) : b ≤ 4*(((3*b+3)/4)/2) := by omega

/-- For one tier, `coverage_to_collision` has inverse-polynomial success if
the padded range is at most cK and the pair-collision probability is at most d/K. -/
theorem adaptive_probability {m t K c d η : ℝ}
    (hK : 0 < K) (hm : K ≤ m) (ht : 0 < t) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ η)
    (scale : t ≤ c*K) (hash : η*K ≤ d) :
    1/(25*c*(1+d)) ≤ (m*(24/25/t))^2/(20*(m*(1/t)+m^2*(η/t))) := by
  have hmp : 0 < m := hK.trans_le hm
  have hfactor : t*(1+m*η) ≤ c*m*(1+d) := calc
    _ ≤ (c*K)*(1+m*η) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ = c*K + (c*m)*(η*K) := by ring
    _ ≤ c*m + (c*m)*d := add_le_add (mul_le_mul_of_nonneg_left hm hc.le)
      (mul_le_mul_of_nonneg_left hash (by positivity))
    _ = _ := by ring
  have e : (m*(24/25/t))^2/(20*(m*(1/t)+m^2*(η/t))) =
      ((24/25:ℝ)^2/20)*m/(t*(1+m*η)) := by
    have h1 : 0 < 1+m*η := by positivity
    field_simp
  rw [e]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hr := mul_nonneg (by norm_num : 0 ≤ (25:ℝ)*(24/25)^2/20 - 1)
    (show 0 ≤ c*m*(1+d) by positivity)
  nlinarith only [hfactor,hr]

/-- Sufficient fixed cap on either adaptive-block branch, with no dependence
on the unknown tier's multiplicity or size in the two sample hypotheses.
H contains the address inflation factor and D the tier-extraction factor. -/
theorem adaptive_sample_budget {m b K K₀ Δ H M L t c D k a : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hb : 1 ≤ b) (hD : 1 ≤ D) (hΔ : 0 < Δ)
    (hL : 0 ≤ L) (ht : 0 < t) (hc : 0 < c)
    (ha : b ≤ 4*a)
    (address : L*K ≤ H*M) (target : t ≤ c*K) (tier : Δ ≤ D*m*b)
    (block : K = K₀ ∨ m ≤ 2*K)
    (cap₁ : 100*c*(H*M)^2*D^2 ≤ k^2*K₀*Δ)
    (cap₂ : 100*c*(H*M)^2*D^2 ≤ k^2*Δ^2) :
    L^2 ≤ (m*(24/25/t)/2)*(k*a)^2 := by
  have hb0 : 0 ≤ b := by linarith
  have hD0 : 0 < D := by linarith
  have ha0 : 0 ≤ a := by linarith
  have core : 50*c*(H*M)^2 ≤ k^2*K*m*b^2 := by
    rcases block with he | hsmall
    · subst K₀
      have hchain := cap₁.trans (mul_le_mul_of_nonneg_left tier (by positivity))
      have hs : D ≤ D^2 := by nlinarith [mul_nonneg hD0.le (sub_nonneg.mpr hD)]
      have hoff := mul_le_mul_of_nonneg_left hs (show 0 ≤ 100*c*(H*M)^2 by positivity)
      have hc' : 100*c*(H*M)^2 ≤ k^2*K*m*b := by
        apply le_of_mul_le_mul_right (a:=D) _ hD0
        nlinarith only [hoff.trans hchain]
      have hbb : b ≤ b^2 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
      have hup := mul_le_mul_of_nonneg_left hbb (show 0 ≤ k^2*K*m by positivity)
      nlinarith only [hc',hup,show 0 ≤ c*(H*M)^2 by positivity]
    · have hs := pow_le_pow_left₀ hΔ.le tier 2
      have hx := cap₂.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg k))
      have hc' : 100*c*(H*M)^2 ≤ k^2*m^2*b^2 := by
        apply le_of_mul_le_mul_right (a:=D^2) _ (sq_pos_of_pos hD0)
        nlinarith only [hx]
      have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ k^2*m*b^2 by positivity)
      nlinarith only [hc',hh]
  have hs := pow_le_pow_left₀ (mul_nonneg hL hK.le) address 2
  have hcore := (mul_le_mul_of_nonneg_left hs (show 0 ≤ 50*c by positivity)).trans core
  have hleft : 50*c*K*L^2 ≤ k^2*m*b^2 := by
    apply le_of_mul_le_mul_right (a:=K) _ hK
    nlinarith only [hcore]
  have hh := (mul_le_mul_of_nonneg_right target (show 0 ≤ 50*L^2 by positivity))
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 ha 2) (show 0 ≤ k^2*m by positivity)
  have h1 : L^2*t ≤ (m*(24/25)/2)*(k*a)^2 := by
    nlinarith only [hh,hleft,hb',show 0 ≤ m*(k*a)^2 by positivity]
  rw [show (m*(24/25/t)/2)*(k*a)^2 = ((m*(24/25)/2)*(k*a)^2)/t by ring]
  exact (le_div_iff₀ ht).2 h1

end PESS.PaperBirthday
