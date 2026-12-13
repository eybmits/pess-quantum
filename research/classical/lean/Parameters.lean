import Matrices

/-! Side lengths for the deterministic search. The only property of the
prime powers needed here is that the preceding power lies below the target.
The common constant C bounds the four fixed primes. -/
namespace PESS.ClassicalBridge.Parameters
open Filter Topology ClassicalMass ClassicalMass.Transfer Matrices Classical
set_option maxHeartbeats 800000
set_option exponentiation.threshold 100001
noncomputable section

def bound (C m : ℕ) := C * 2^(19980*m/100000 + 1)

theorem power_bound {m p k r C : ℕ} (hp : p ≤ C) (hr : r ≤ 19980)
    (h : (p^k)^100000 ≤ 2^(r*m)) : p^(k+1) ≤ bound C m := by
  have hh : p^k ≤ 2^(19980*m/100000+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
    conv_rhs => rw [← pow_mul]
    have hx := Nat.mul_le_mul_right m hr
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul hp hh

theorem poly (C : ℕ) : ∀ᶠ n : ℕ in atTop, C * n^4 ≤ 2^n := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (C:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change (C:ℝ) * ((n:ℝ)^4 * (1 / (2:ℝ))^n) < 1 at hn
  rw [div_pow, one_pow, ← mul_assoc, ← div_eq_mul_one_div, div_lt_iff₀ (by positivity),
    one_mul] at hn
  exact_mod_cast hn.le

theorem five_fit (C : ℕ) : ∀ᶠ m : ℕ in atTop,
    bound C m ^ 5 * (m+6)^4 ≤ budget m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (poly (C^5*2000^4))
  filter_upwards [eventually_ge_atTop (1000*(N+2))] with m hm
  have h := hN (m/1000) (by omega)
  have hc : C^5 * (m+6)^4 ≤ 2^(m/1000) := by
    apply le_trans _ h
    rw [Nat.mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hb : 2^(m+5) ≤ budget m := by
    unfold budget
    rw [show m+6 = (m+5)+1 from rfl, pow_succ (2:ℕ) (m+5)]
    have h2 : (2:ℕ)^1 ≤ 2^(m+5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold bound
  rw [mul_pow, ← pow_mul, Nat.mul_right_comm]
  calc
    _ ≤ 2^(m/1000) * 2^((19980*m/100000+1)*5) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^(m+5) := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
    _ ≤ _ := hb

def width (m a b c d : ℕ) :=
  let step := 2 * (a*b*c*d)
  step * (budget m / (step * (m+6)^4))

theorem prefix_fit (m a b c d : ℕ) : width m a b c d * (m+6)^4 ≤ budget m := by
  unfold width
  dsimp only
  rw [Nat.mul_right_comm]
  exact Nat.mul_div_le _ _

structure Schedule (P : Params) (C m : ℕ) : Prop where
  width_eq : P.U = width m P.a P.b P.c P.d
  ha : P.a ≤ bound C m
  hb : P.b ≤ bound C m
  hc : P.c ≤ bound C m
  hd : P.d ≤ bound C m

theorem fits (Q : ℕ → Params) (C : ℕ)
    (hs : ∀ᶠ m in atTop, Schedule (Q m) C m) :
    ∀ᶠ m in atTop, ∀ i, side (Q m) m i * (m+6)^4 ≤ budget m := by
  filter_upwards [hs, five_fit C] with m h hfit i
  cases i using Fin.addCases with
  | left i =>
    rw [side, Fin.append_left, h.width_eq]
    exact prefix_fit _ _ _ _ _
  | right j =>
    rw [side, Fin.append_right]
    apply le_trans _ hfit
    apply Nat.mul_le_mul_right
    fin_cases j
    · exact Nat.pow_le_pow_left h.ha _
    · exact Nat.pow_le_pow_left h.ha _
    · exact Nat.pow_le_pow_left h.ha _
    · exact Nat.pow_le_pow_left h.hb _
    · rw [show (5:ℕ) = 3+2 by decide, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h.hc 3) (Nat.pow_le_pow_left h.hb 2)
    · exact h.hd.trans (by simpa using
        Nat.pow_le_pow_right ((NeZero.pos _).trans_le h.hd) (show (1:ℕ) ≤ 5 by decide))

/-- The selected power is at least the threshold, and the previous
power is below it. All comparisons have been raised to 100000. -/
def chosen (p r m a : ℕ) : Prop :=
  ∃ k : ℕ, a = p^(k+1) ∧ (p^k)^100000 < 2^(r*m) ∧ 2^(r*m) ≤ a^100000

theorem chosen.le {p r m a C : ℕ} (h : chosen p r m a) (hp : p ≤ C)
    (hr : r ≤ 19980) : a ≤ bound C m := by
  obtain ⟨k, rfl, hk, _⟩ := h
  exact power_bound hp hr hk.le

/-- Only sizes are needed here. Coprimality is needed in the separate
congruence estimate. -/
structure Sizes (P : Params) (p₀ p₁ p₂ p₃ m : ℕ) : Prop where
  prefix_width : P.U = width m P.a P.b P.c P.d
  level0 : chosen p₀ 18624 m P.a
  level1 : chosen p₁ 19980 m P.b
  level2 : chosen p₂ 19828 m P.c
  level3 : chosen p₃ 19315 m P.d

/-- The paper's prescribed rates imply the side condition. Hence for these
choices the three remaining estimates suffice for the actual legal-input
failure limit. This theorem does not assume any lower bound on success. -/
theorem conditional_limit (Q : ℕ → Params) (plans : ∀ m : ℕ, Plan (Q m) m)
    (p₀ p₁ p₂ p₃ : ℕ)
    (hs : ∀ᶠ m in atTop, Sizes (Q m) p₀ p₁ p₂ p₃ m)
    (waste variance work : ℕ → ℝ)
    (hw : Tendsto waste atTop (𝓝 0)) (hv : Tendsto variance atTop (𝓝 0))
    (ho : Tendsto work atTop (𝓝 0))
    (hbox : ∀ᶠ m in atTop, ∀ q ∈ boxes (side (Q m) m) (budget m),
      (trial (plans m) q).waste ≤ waste m ∧
      (trial (plans m) q).second ≤ variance m ∧
      (trial (plans m) q).overflow ≤ work m) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      failed (Q m) (success (plans m)) a.val)) atTop (𝓝 0) := by
  apply matrix_search_limit Q plans waste variance work hw hv ho _ hbox
  apply fits Q (p₀+p₁+p₂+p₃)
  filter_upwards [hs] with m h
  exact ⟨h.prefix_width, h.level0.le (by omega) (by decide),
    h.level1.le (by omega) (by decide), h.level2.le (by omega) (by decide),
    h.level3.le (by omega) (by decide)⟩

set_option pp.fullNames true
#print axioms conditional_limit
#print axioms power_bound
#print axioms five_fit
#print axioms prefix_fit
#print axioms fits
end
end PESS.ClassicalBridge.Parameters
