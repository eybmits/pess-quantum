module
public import PESS.PrimeHash
public import PESS.SamplePartners
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Uniform sampling without replacement

The probability space is the actual finite collection of `k`-element subsets
of the input domain. Marginals are proved by finite counting, rather than
assumed as a sampling interface. Random-bit rejection caps and quantum search
are separate from this finite-law theorem.
-/

namespace PESS.DenseAlgorithmSampling

open scoped BigOperators
open PESS.DenseBin

variable {α : Type*} [DecidableEq α]

noncomputable section

omit [DecidableEq α] in
theorem sample_family_nonempty (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card) :
    Nonempty (domain.powersetCard k) := by
  have hne : (domain.powersetCard k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
    omega
  obtain ⟨s, hs⟩ := hne
  exact ⟨⟨s, hs⟩⟩

def sampleLaw (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card) :
    Law (domain.powersetCard k) :=
  letI := sample_family_nonempty domain k hk
  PESS.PrimeHash.uniformLaw _

omit [DecidableEq α] in
theorem sample_mass (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (E : Finset α → Prop) [DecidablePred E] :
    (sampleLaw domain k hk).mass (fun s => E s.val) =
      (((domain.powersetCard k).filter E).card : ℝ) / domain.card.choose k := by
  simp only [Law.mass, Law.restricted, Law.expect, sampleLaw, PESS.PrimeHash.uniformLaw,
    Fintype.card_coe, Finset.card_powersetCard]
  rw [← Finset.mul_sum,
    Finset.sum_coe_sort (domain.powersetCard k) (fun s => if E s then (1 : ℝ) else 0),
    Finset.sum_boole]
  ring

theorem subset_mass (domain fixed : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hf : fixed ⊆ domain) (hfk : fixed.card ≤ k) :
    (sampleLaw domain k hk).mass (fun s => fixed ⊆ s.val) =
      ((domain.card - fixed.card).choose (k - fixed.card) : ℝ) / domain.card.choose k := by
  rw [sample_mass, Finset.card_filter_powersetCard_subset fixed domain k hf hfk]

theorem choose_ratio_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) / n.choose k = (k : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have h := Nat.choose_mul (n := n) (k := k) hk
  simp only [Nat.choose_one_right] at h
  have hr : (n.choose k : ℝ) * k = n * (n - 1).choose (k - 1) := by exact_mod_cast h
  apply (div_eq_div_iff hc.ne' hn.ne').mpr
  nlinarith

theorem member_mass (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk1 : 1 ≤ k) {x : α} (hx : x ∈ domain) :
    (sampleLaw domain k hk).mass (fun s => x ∈ s.val) = (k : ℝ) / domain.card := by
  have hm := subset_mass domain {x} k hk (by simpa using hx) (by simpa using hk1)
  simpa [choose_ratio_one hk1 hk] using hm

theorem choose_ratio_two {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n - 2).choose (k - 2) : ℝ) / n.choose k =
      (k : ℝ) * (k - 1) / ((n : ℝ) * (n - 1)) := by
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have h1 := Nat.choose_mul (n := n) (k := k) (s := 1) (by omega)
  have h2 := Nat.choose_mul (n := n - 1) (k := k - 1) (s := 1) (by omega)
  simp only [Nat.choose_one_right] at h1 h2
  have hnn : n - 1 - 1 = n - 2 := by omega
  have hkk : k - 1 - 1 = k - 2 := by omega
  rw [hnn, hkk] at h2
  have hr1 : (n.choose k : ℝ) * k = n * (n - 1).choose (k - 1) := by exact_mod_cast h1
  have hr2 : ((n - 1).choose (k - 1) : ℝ) * (k - 1) =
      ((n : ℝ) - 1) * (n - 2).choose (k - 2) := by
    have hc2 : (((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) =
        (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by exact_mod_cast h2
    simpa only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_one] using hc2
  apply (div_eq_div_iff hc.ne' (by positivity : (n : ℝ) * (n - 1) ≠ 0)).mpr
  linear_combination -(k - 1 : ℝ) * hr1 - (n : ℝ) * hr2

theorem pair_mass (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk2 : 2 ≤ k) {x y : α} (hx : x ∈ domain) (hy : y ∈ domain) (hxy : x ≠ y) :
    (sampleLaw domain k hk).mass (fun s => x ∈ s.val ∧ y ∈ s.val) =
      (k : ℝ) * (k - 1) / ((domain.card : ℝ) * (domain.card - 1)) := by
  have hcard : ({x, y} : Finset α).card = 2 := by simp [hxy]
  have hsub : ({x, y} : Finset α) ⊆ domain := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hm := subset_mass domain {x, y} k hk hsub (by simpa only [hcard] using hk2)
  simp_rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hm
  simpa [hcard, choose_ratio_two hk2 hk] using hm

theorem pair_mass_le_square (domain : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk2 : 2 ≤ k) {x y : α} (hx : x ∈ domain) (hy : y ∈ domain) (hxy : x ≠ y) :
    (sampleLaw domain k hk).mass (fun s => x ∈ s.val ∧ y ∈ s.val) ≤
      ((k : ℝ) / domain.card) ^ 2 := by
  rw [pair_mass domain k hk hk2 hx hy hxy, div_pow]
  have hn : (1 : ℝ) < domain.card := by exact_mod_cast (show 1 < domain.card by omega)
  have hkn : (k : ℝ) ≤ domain.card := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < domain.card * (domain.card - 1))
    (by positivity : (0 : ℝ) < (domain.card : ℝ) ^ 2)).mpr
  have hprod : 0 ≤ (domain.card : ℝ) * k * (domain.card - k) := by positivity
  nlinarith

def hits (U sample : Finset α) : ℝ := ∑ x ∈ U, if x ∈ sample then 1 else 0

theorem hits_eq_card (U sample : Finset α) : hits U sample = (sample ∩ U).card := by
  rw [hits, Finset.sum_boole]
  have hset : U.filter (fun x => x ∈ sample) = sample ∩ U := by
    ext x
    simp [and_comm]
  rw [hset]

theorem hits_square (U sample : Finset α) :
    hits U sample ^ 2 = ∑ x ∈ U, ∑ y ∈ U, if x ∈ sample ∧ y ∈ sample then (1 : ℝ) else 0 := by
  simp only [hits, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ sample <;> by_cases hy : y ∈ sample <;> simp [hx, hy]

variable {Ω : Type*} [Fintype Ω]

omit [DecidableEq α] in
theorem expect_finset_sum (p : Law Ω) (U : Finset α) (f : α → Ω → ℝ) :
    p.expect (fun ω => ∑ x ∈ U, f x ω) = ∑ x ∈ U, p.expect (f x) := by
  simp only [Law.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_hits (p : Law Ω) (U : Finset α) (sample : Ω → Finset α) :
    p.expect (fun ω => hits U (sample ω)) =
      ∑ x ∈ U, p.mass (fun ω => x ∈ sample ω) := by
  simp only [hits]
  rw [expect_finset_sum]
  simp only [Law.mass, Law.restricted]

theorem expect_hits_square (p : Law Ω) (U : Finset α) (sample : Ω → Finset α) :
    p.expect (fun ω => hits U (sample ω) ^ 2) =
      ∑ x ∈ U, ∑ y ∈ U, p.mass (fun ω => x ∈ sample ω ∧ y ∈ sample ω) := by
  simp_rw [hits_square, expect_finset_sum]
  simp only [Law.mass, Law.restricted]

/-- The first moment is derived from the exact uniform sampling law. -/
theorem sample_hits_mean (domain U : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk1 : 1 ≤ k) (hU : U ⊆ domain) :
    (sampleLaw domain k hk).expect (fun s => hits U s.val) =
      (k : ℝ) * U.card / domain.card := by
  rw [expect_hits]
  calc
    (∑ x ∈ U, (sampleLaw domain k hk).mass fun s => x ∈ s.val) =
        ∑ _x ∈ U, (k : ℝ) / domain.card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact member_mass domain k hk hk1 (hU hx)
    _ = _ := by simp; ring

/-- Negative pair covariance gives the needed second moment without independence. -/
theorem sample_hits_second (domain U : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk2 : 2 ≤ k) (hU : U ⊆ domain) :
    (sampleLaw domain k hk).expect (fun s => hits U s.val ^ 2) ≤
      ((k : ℝ) * U.card / domain.card) ^ 2 + (k : ℝ) * U.card / domain.card := by
  rw [expect_hits_square]
  let q : ℝ := k / domain.card
  calc
    (∑ x ∈ U, ∑ y ∈ U, (sampleLaw domain k hk).mass (fun s => x ∈ s.val ∧ y ∈ s.val)) ≤
        ∑ x ∈ U, ∑ y ∈ U, ((if x = y then q else 0) + q ^ 2) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      by_cases heq : x = y
      · subst y
        have hm := member_mass domain k hk (by omega) (hU hx)
        simp only [and_self] at *
        rw [hm]
        simp only [ite_true]
        exact le_add_of_nonneg_right (sq_nonneg q)
      · simpa [heq, q] using pair_mass_le_square domain k hk hk2 (hU hx) (hU hy) heq
    _ = _ := by
      simp [Finset.sum_add_distrib, q]
      ring

/-- A finite-law Chebyshev estimate specialized to the sampling threshold. -/
theorem half_mean_probability (p : Law Ω) (Z : Ω → ℝ) (μ : ℝ)
    (hμ : 8 ≤ μ) (hmean : p.expect Z = μ)
    (hsecond : p.expect (fun ω => Z ω ^ 2) ≤ μ ^ 2 + μ) :
    (1 : ℝ) / 2 ≤ p.mass (fun ω => μ / 2 ≤ Z ω) := by
  have hμpos : 0 < μ := by linarith
  have hcenter : p.expect (fun ω => (Z ω - μ) ^ 2) ≤ μ := by
    calc
      p.expect (fun ω => (Z ω - μ) ^ 2) =
          p.expect (fun ω => (Z ω ^ 2 + (-2 * μ) * Z ω) + μ ^ 2) := by
        congr 1
        funext ω
        ring
      _ = p.expect (fun ω => Z ω ^ 2) + (-2 * μ) * p.expect Z + μ ^ 2 := by
        rw [p.expect_add, p.expect_add, p.expect_mul_const, p.expect_const]
      _ ≤ μ := by rw [hmean]; linarith
  have hmark : (μ ^ 2 / 4) * p.mass (fun ω => Z ω < μ / 2) ≤ μ := by
    have hpt : ∀ ω, (μ ^ 2 / 4) * (if Z ω < μ / 2 then (1 : ℝ) else 0) ≤
        (Z ω - μ) ^ 2 := by
      intro ω
      by_cases h : Z ω < μ / 2
      · simp only [h, ite_true, mul_one]
        nlinarith [sq_nonneg (Z ω - μ / 2)]
      · simp only [h, ite_false, mul_zero]
        exact sq_nonneg _
    have hm := p.expect_mono hpt
    rw [p.expect_mul_const] at hm
    exact hm.trans hcenter
  have hbad : p.mass (fun ω => Z ω < μ / 2) ≤ 1 / 2 := by
    have hden : 0 < μ ^ 2 / 4 := by positivity
    calc
      p.mass (fun ω => Z ω < μ / 2) ≤ μ / (μ ^ 2 / 4) :=
        (le_div_iff₀ hden).mpr (by nlinarith [hmark])
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ hden).mpr
        nlinarith [mul_nonneg hμpos.le (sub_nonneg.mpr hμ)]
  have htotal : p.mass (fun ω => μ / 2 ≤ Z ω) + p.mass (fun ω => Z ω < μ / 2) = 1 := by
    simp only [Law.mass, Law.restricted, Law.expect]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ ω, p.weight ω := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : μ / 2 ≤ Z ω
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      _ = 1 := p.weight_sum
  linarith

/-- Actual sampling without replacement hits at least half its mean with probability one half. -/
theorem sample_hits_half_probability (domain U : Finset α) (k : ℕ) (hk : k ≤ domain.card)
    (hk2 : 2 ≤ k) (hU : U ⊆ domain)
    (hμ : (8 : ℝ) ≤ (k : ℝ) * U.card / domain.card) :
    (1 : ℝ) / 2 ≤ (sampleLaw domain k hk).mass (fun s =>
      ((k : ℝ) * U.card / domain.card) / 2 ≤ hits U s.val) := by
  apply half_mean_probability
  · exact hμ
  · exact sample_hits_mean domain U k hk (by omega) hU
  · exact sample_hits_second domain U k hk hk2 hU

/-- Monotonicity of finite event probabilities. -/
theorem mass_mono (p : Law Ω) (E F : Ω → Prop) (h : ∀ ω, E ω → F ω) :
    p.mass E ≤ p.mass F := by
  classical
  unfold Law.mass Law.restricted
  apply p.expect_mono
  intro ω
  by_cases he : E ω
  · simp [he, h ω he]
  · by_cases hf : F ω <;> simp [he, hf]

variable {β : Type*} [DecidableEq β]

def nontrivialInputs (f : α → β) (domain : Finset α) : Finset α :=
  domain.filter (PESS.SamplePartners.nonsingleton f domain)

/-- Collision excess cannot exceed the number of elements in nonsingleton fibers. -/
theorem excess_le_nontrivialInputs (f : α → β) (domain : Finset α) :
    domain.card - (domain.image f).card ≤ (nontrivialInputs f domain).card := by
  let singletonInputs := domain.filter (fun x => ¬PESS.SamplePartners.nonsingleton f domain x)
  have hinj : Set.InjOn f (↑singletonInputs : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hxnot := (Finset.mem_filter.mp hx).2
    apply hxnot
    exact ⟨y, (Finset.mem_filter.mp hy).1, (fun h => hne h.symm), hxy.symm⟩
  have hcard : singletonInputs.card ≤ (domain.image f).card := by
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := domain) (p := PESS.SamplePartners.nonsingleton f domain)
  change (nontrivialInputs f domain).card + singletonInputs.card = domain.card at hsplit
  omega

theorem hits_nontrivial_eq (f : α → β) (domain sample : Finset α) (hsub : sample ⊆ domain) :
    hits (nontrivialInputs f domain) sample =
      (PESS.SamplePartners.sampledNontrivial f domain sample).card := by
  rw [hits_eq_card]
  have hset : sample ∩ nontrivialInputs f domain =
      PESS.SamplePartners.sampledNontrivial f domain sample := by
    ext x
    simp only [Finset.mem_inter, nontrivialInputs, PESS.SamplePartners.sampledNontrivial,
      Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hn⟩
      exact ⟨hx, hn⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, hsub hx, hn⟩
  rw [hset]

/-- Sampling gives either an internal collision or sufficiently many searchable partners. -/
theorem useful_sample_probability (f : α → β) (domain : Finset α)
    (k : ℕ) (hk : k ≤ domain.card) (hk2 : 2 ≤ k)
    (hμ : (8 : ℝ) ≤ (k : ℝ) * (nontrivialInputs f domain).card / domain.card) :
    (1 : ℝ) / 2 ≤ (sampleLaw domain k hk).mass (fun s =>
      (∃ x ∈ s.val, ∃ y ∈ s.val, x ≠ y ∧ f x = f y) ∨
      ((k : ℝ) * (nontrivialInputs f domain).card / domain.card) / 2 ≤
        (PESS.SamplePartners.outsidePartners f domain s.val).card) := by
  refine (sample_hits_half_probability domain (nontrivialInputs f domain) k hk hk2
    (Finset.filter_subset _ _) hμ).trans ?_
  apply mass_mono
  intro s hs
  have hsub : s.val ⊆ domain := (Finset.mem_powersetCard.mp s.property).1
  rw [hits_nontrivial_eq f domain s.val hsub] at hs
  rcases PESS.SamplePartners.sample_collision_or_partner_bound f domain s.val with hc | hp
  · exact Or.inl hc
  · right
    exact hs.trans (by exact_mod_cast hp)

/-- The manuscript's numerical sample budget implies the actual useful-sample event. -/
theorem useful_sample_from_excess (f : α → β) (domain : Finset α)
    (k : ℕ) (hk : k ≤ domain.card) (B K : ℝ)
    (hK : 0 < K) (hB : (domain.card : ℝ) ≤ B)
    (hF : K ≤ (domain.card - (domain.image f).card : ℕ))
    (hbudget : 8 * B ≤ (k : ℝ) * K) :
    (1 : ℝ) / 2 ≤ (sampleLaw domain k hk).mass (fun s =>
      (∃ x ∈ s.val, ∃ y ∈ s.val, x ≠ y ∧ f x = f y) ∨
      (k : ℝ) * K / (2 * B) ≤ (PESS.SamplePartners.outsidePartners f domain s.val).card) := by
  have hKU : K ≤ ((nontrivialInputs f domain).card : ℝ) :=
    hF.trans (by exact_mod_cast excess_le_nontrivialInputs f domain)
  have hUb : ((nontrivialInputs f domain).card : ℝ) ≤ domain.card := by
    exact_mod_cast Finset.card_filter_le domain (PESS.SamplePartners.nonsingleton f domain)
  have hb : (0 : ℝ) < domain.card := hK.trans_le (hKU.trans hUb)
  have hBpos : 0 < B := hb.trans_le hB
  have hKB : K ≤ B := hKU.trans (hUb.trans hB)
  have hk8 : (8 : ℝ) ≤ k := by
    have hmul : (k : ℝ) * K ≤ k * B := mul_le_mul_of_nonneg_left hKB (Nat.cast_nonneg _)
    have h := hbudget.trans hmul
    exact (mul_le_mul_iff_left₀ hBpos).mp (by nlinarith [h])
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hmean : (8 : ℝ) ≤ (k : ℝ) * (nontrivialInputs f domain).card / domain.card := by
    apply (le_div_iff₀ hb).mpr
    have hmul := mul_le_mul_of_nonneg_left hKU (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    nlinarith
  have hthreshold : (k : ℝ) * K / (2 * B) ≤
      ((k : ℝ) * (nontrivialInputs f domain).card / domain.card) / 2 := by
    have hh : (k : ℝ) * K / B ≤ (k : ℝ) * (nontrivialInputs f domain).card / domain.card := by
      calc
        (k : ℝ) * K / B ≤ (k : ℝ) * (nontrivialInputs f domain).card / B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKU (Nat.cast_nonneg _)) hBpos.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb hB
    calc
      (k : ℝ) * K / (2 * B) = ((k : ℝ) * K / B) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hh (by norm_num)
  refine (useful_sample_probability f domain k hk hk2 hmean).trans ?_
  apply mass_mono
  intro s hs
  exact hs.imp id (fun h => hthreshold.trans h)

end

end PESS.DenseAlgorithmSampling
