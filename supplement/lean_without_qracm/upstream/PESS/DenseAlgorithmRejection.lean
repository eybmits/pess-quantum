module
public import PESS.DenseAlgorithmSampling
public import PESS.ProbabilisticControl
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Actual capped rejection control

One draw is validated against an explicit eligible set; rejected draws return
`none`. `retryLaw` implements a fresh bounded sequence of such draws. Thus the
law below is derived from actual stopping control, not postulated as an ideal
uniform-sampling primitive.
-/

namespace PESS.DenseAlgorithmRejection

open scoped BigOperators
open PESS.DenseBin PESS.ProbabilisticControl

noncomputable section

variable {α : Type*} [Fintype α]

attribute [local instance] Classical.propDecidable

theorem mass_eq_sum (p : Law α) (E : α → Prop) :
    p.mass E = ∑ x, if E x then p.weight x else 0 := by
  simp only [Law.mass, Law.restricted, Law.expect]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [h]

theorem mass_complement (p : Law α) (E : α → Prop) :
    p.mass (fun x => ¬E x) = 1 - p.mass E := by
  have htotal : p.mass (fun x => ¬E x) + p.mass E = 1 := by
    unfold Law.mass Law.restricted
    rw [← p.expect_add]
    calc
      _ = p.expect (fun _ => 1) := by
        congr 1
        funext x
        by_cases h : E x <;> simp [h]
      _ = 1 := p.expect_const 1
  exact (eq_sub_iff_add_eq).mpr htotal

def validatedDraw (p : Law α) (E : α → Prop) : Law (Option α) where
  weight o := match o with
    | none => p.mass (fun x => ¬E x)
    | some x => if E x then p.weight x else 0
  weight_nonneg o := by
    cases o with
    | none => exact p.mass_nonneg _
    | some x =>
      change 0 ≤ if E x then p.weight x else 0
      split_ifs
      · exact p.weight_nonneg x
      · rfl
  weight_sum := by
    rw [Fintype.sum_option, mass_complement, ← mass_eq_sum]
    ring

def cappedReject (p : Law α) (E : α → Prop) (cap : ℕ) : Law (Option α) :=
  retryLaw (validatedDraw p E) cap

theorem capped_failure (p : Law α) (E : α → Prop) (cap : ℕ) :
    (cappedReject p E cap).weight none = (1 - p.mass E) ^ cap := by
  rw [cappedReject, retry_failure]
  simp only [validatedDraw, mass_complement]

theorem capped_support (p : Law α) (E : α → Prop) (cap : ℕ) (x : α) (hx : ¬E x) :
    (cappedReject p E cap).weight (some x) = 0 := by
  apply retry_preserves_support (validatedDraw p E) E
  · intro y hy
    simp [validatedDraw, hy]
  · exact hx

theorem capped_equal_eligible_weights (p : Law α) (E : α → Prop) (cap : ℕ)
    (x y : α) (hx : E x) (hy : E y) (hxy : p.weight x = p.weight y) :
    (cappedReject p E cap).weight (some x) = (cappedReject p E cap).weight (some y) := by
  change retryWeight (validatedDraw p E) cap (some x) =
    retryWeight (validatedDraw p E) cap (some y)
  induction cap with
  | zero => rfl
  | succ cap ih =>
    simp only [retryWeight]
    rw [ih]
    simp only [validatedDraw, hx, hy, ite_true, hxy]

/-- Conditioned on eventual acceptance, capped uniform draws are exactly uniform on eligible inputs. -/
theorem capped_uniform_weight [Nonempty α] (E : α → Prop) (cap : ℕ)
    (hE : 0 < (Finset.univ.filter E).card) (x : α) :
    (cappedReject (PESS.PrimeHash.uniformLaw α) E cap).weight (some x) =
      if E x then
        (1 - (cappedReject (PESS.PrimeHash.uniformLaw α) E cap).weight none) /
          (Finset.univ.filter E).card else 0 := by
  by_cases hx : E x
  · simp only [hx, ite_true]
    have hsum := attempt_sum_some (cappedReject (PESS.PrimeHash.uniformLaw α) E cap)
    have heq : (∑ y, (cappedReject (PESS.PrimeHash.uniformLaw α) E cap).weight (some y)) =
        (Finset.univ.filter E).card *
          (cappedReject (PESS.PrimeHash.uniformLaw α) E cap).weight (some x) := by
      calc
        _ = ∑ y, if E y then
            (cappedReject (PESS.PrimeHash.uniformLaw α) E cap).weight (some x) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : E y
          · simp only [hy, ite_true]
            exact capped_equal_eligible_weights _ E cap y x hy hx rfl
          · simp [hy, capped_support _ E cap y hy]
        _ = _ := by rw [← Finset.sum_filter]; simp
    have hc : (0 : ℝ) < (Finset.univ.filter E).card := by exact_mod_cast hE
    apply (eq_div_iff hc.ne').mpr
    nlinarith [heq, hsum]
  · simp [hx, capped_support _ E cap x hx]

/-- A per-draw acceptance lower bound yields the exact geometric cap loss. -/
theorem capped_failure_bound (p : Law α) (E : α → Prop) (cap : ℕ)
    (hE : (1 : ℝ) / 4 ≤ p.mass E) :
    (cappedReject p E cap).weight none ≤ (3 / 4 : ℝ) ^ cap := by
  rw [capped_failure]
  have hf : 0 ≤ 1 - p.mass E := by
    rw [← mass_complement]
    exact p.mass_nonneg _
  exact pow_le_pow_left₀ hf (by linarith) cap

/-- A polynomial-bit explicit cap; every selection loses at most 1/(32*(k+1)). -/
def rejectionCap (k : ℕ) : ℕ := 4 * ((k + 1).size + 5)

theorem rejectionCap_loss (k : ℕ) :
    (k + 1 : ℝ) * (3 / 4 : ℝ) ^ rejectionCap k ≤ 1 / 32 := by
  have hbase : (3 / 4 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 4)
    hbase ((k + 1).size + 5)
  rw [← pow_mul] at hpow
  have hsize : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1).size := by
    exact_mod_cast (Nat.lt_size_self (k + 1)).le
  have hm := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ k + 1)
  have hmult := mul_le_mul_of_nonneg_right hsize
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((k + 1).size + 5))
  have heq : (2 : ℝ) ^ (k + 1).size * (1 / 2 : ℝ) ^ ((k + 1).size + 5) = 1 / 32 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  exact hm.trans (hmult.trans_eq heq)

/-- The validation law is exactly the pushforward of one actual draw. -/
theorem validatedDraw_pushforward (p : Law α) (E : α → Prop) (o : Option α) :
    (validatedDraw p E).weight o =
      ∑ x, if (if E x then some x else none) = o then p.weight x else 0 := by
  cases o with
  | none =>
    rw [show (validatedDraw p E).weight none = p.mass (fun x => ¬E x) by rfl, mass_eq_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : E x <;> simp [h]
  | some y =>
    rw [Finset.sum_eq_single y]
    · by_cases h : E y <;> simp [validatedDraw, h]
    · intro x _ hxy
      by_cases h : E x <;> simp [h, hxy]
    · simp

variable [DecidableEq α] [Nonempty α]

def fresh (domain chosen : Finset α) (x : α) : Prop := x ∈ domain ∧ x ∉ chosen

omit [Nonempty α] in
theorem fresh_card (domain chosen : Finset α) (hsub : chosen ⊆ domain) :
    (Finset.univ.filter (fresh domain chosen)).card = domain.card - chosen.card := by
  have hset : Finset.univ.filter (fresh domain chosen) = domain \ chosen := by
    ext x
    simp [fresh]
  rw [hset, Finset.card_sdiff_of_subset hsub]

theorem fresh_mass (domain chosen : Finset α) (hsub : chosen ⊆ domain) :
    (PESS.PrimeHash.uniformLaw α).mass (fresh domain chosen) =
      ((domain.card - chosen.card : ℕ) : ℝ) / Fintype.card α := by
  rw [PESS.PrimeHash.uniform_mass, fresh_card domain chosen hsub]

/-- Padded random ranks accept a fresh valid input with probability at least one quarter. -/
theorem fresh_acceptance_lower (domain chosen : Finset α) (hsub : chosen ⊆ domain)
    (hsmall : 2 * chosen.card < domain.card)
    (hpad : Fintype.card α < 2 * domain.card) :
    (1 : ℝ) / 4 ≤ (PESS.PrimeHash.uniformLaw α).mass (fresh domain chosen) := by
  rw [fresh_mass domain chosen hsub]
  have hR : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs : (2 : ℝ) * chosen.card < domain.card := by exact_mod_cast hsmall
  have hP : (Fintype.card α : ℝ) < 2 * domain.card := by exact_mod_cast hpad
  rw [Nat.cast_sub (Finset.card_le_card hsub)]
  apply (le_div_iff₀ hR).mpr
  nlinarith

/-- The actual capped fresh-rank draw has the claimed logarithmic abort cap. -/
theorem fresh_capped_loss (domain chosen : Finset α) (hsub : chosen ⊆ domain)
    (hsmall : 2 * chosen.card < domain.card)
    (hpad : Fintype.card α < 2 * domain.card) (k : ℕ) :
    (k + 1 : ℝ) *
      (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain chosen) (rejectionCap k)).weight none ≤
        1 / 32 := by
  have h := capped_failure_bound (PESS.PrimeHash.uniformLaw α) (fresh domain chosen)
    (rejectionCap k) (fresh_acceptance_lower domain chosen hsub hsmall hpad)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (rejectionCap_loss k)

/-- Exact accepted-state probabilities for one capped fresh selection. -/
theorem fresh_capped_weight (domain chosen : Finset α) (hsub : chosen ⊆ domain)
    (hcard : chosen.card < domain.card) (cap : ℕ) (x : α) :
    (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain chosen) cap).weight (some x) =
      if fresh domain chosen x then
        (1 - (1 - ((domain.card - chosen.card : ℕ) : ℝ) / Fintype.card α) ^ cap) /
          ((domain.card - chosen.card : ℕ) : ℝ)
      else 0 := by
  rw [capped_uniform_weight _ _ (by rw [fresh_card domain chosen hsub]; omega),
    capped_failure, fresh_mass domain chosen hsub, fresh_card domain chosen hsub]

end

end PESS.DenseAlgorithmRejection
