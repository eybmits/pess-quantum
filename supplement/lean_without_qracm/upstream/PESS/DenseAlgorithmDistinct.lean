module
public import PESS.DenseAlgorithmRejection

@[expose] public section

/-!
# Capped distinct-rank sampling

Successful output weights enumerate actual paths by their final inserted rank.
Every path step is `cappedReject`, the proved finite sequence of fresh uniform
padded rank draws. Thus each transition is an executed rejection procedure.
The final failure atom collects paths aborted at any step.
-/

namespace PESS.DenseAlgorithmDistinct

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmRejection

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Probability of successful paths ending in the specified set after `k` selections. -/
def sampleWeight (domain : Finset α) (cap : ℕ) : ℕ → Finset α → ℝ
  | 0, out => if out = ∅ then 1 else 0
  | k + 1, out => ∑ x ∈ out,
      sampleWeight domain cap k (out.erase x) *
      (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain (out.erase x)) cap).weight (some x)

def singleSurvival (R b cap k : ℕ) : ℝ :=
  1 - (1 - ((b - k : ℕ) : ℝ) / R) ^ cap

def pathFactor (R b cap : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (k + 1 : ℝ) * pathFactor R b cap k * (singleSurvival R b cap k / (b - k : ℕ))

def survival (R b cap : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => survival R b cap k * singleSurvival R b cap k

theorem sampleWeight_nonneg (domain : Finset α) (cap k : ℕ) (out : Finset α) :
    0 ≤ sampleWeight domain cap k out := by
  induction k generalizing out with
  | zero => simp only [sampleWeight]; split_ifs <;> norm_num
  | succ k ih =>
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (ih _) (Law.weight_nonneg _ _)

/-- The exact successful path weight depends only on the output cardinality. -/
theorem sampleWeight_profile (domain : Finset α) (cap k : ℕ) (out : Finset α) :
    sampleWeight domain cap k out =
      if out ⊆ domain ∧ out.card = k then pathFactor (Fintype.card α) domain.card cap k else 0 := by
  induction k generalizing out with
  | zero =>
    by_cases h : out = ∅
    · subst out; simp [sampleWeight, pathFactor]
    · have hc : out.card ≠ 0 := by simpa using h
      simp [sampleWeight, h, hc]
  | succ k ih =>
    by_cases hv : out ⊆ domain ∧ out.card = k + 1
    · rw [ite_eq_left hv]
      unfold sampleWeight
      have hk : k < domain.card := by have := Finset.card_le_card hv.1; omega
      have each : ∀ x ∈ out,
          sampleWeight domain cap k (out.erase x) *
            (cappedReject (PESS.PrimeHash.uniformLaw α) (fresh domain (out.erase x)) cap).weight (some x) =
          pathFactor (Fintype.card α) domain.card cap k *
            (singleSurvival (Fintype.card α) domain.card cap k / (domain.card - k : ℕ)) := by
        intro x hx
        have hsub : out.erase x ⊆ domain := (Finset.erase_subset _ _).trans hv.1
        have hcard : (out.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hv.2]; omega
        rw [ih, ite_eq_left ⟨hsub, hcard⟩, fresh_capped_weight domain (out.erase x) hsub (by omega)]
        have hf : fresh domain (out.erase x) x := ⟨hv.1 hx, Finset.notMem_erase _ _⟩
        simp only [hf, ite_true, hcard, singleSurvival]
      calc
        _ = ∑ x ∈ out, pathFactor (Fintype.card α) domain.card cap k *
            (singleSurvival (Fintype.card α) domain.card cap k / (domain.card - k : ℕ)) := by
          exact Finset.sum_congr rfl each
        _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, hv.2, pathFactor]
          push_cast
          ring
    · rw [ite_eq_right hv]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hp : out.erase x ⊆ domain ∧ (out.erase x).card = k
      · by_cases hxd : x ∈ domain
        · exfalso
          apply hv
          constructor
          · intro y hy
            by_cases hyx : y = x
            · simpa [hyx] using hxd
            · exact hp.1 (Finset.mem_erase.mpr ⟨hyx, hy⟩)
          · have hcard := Finset.card_erase_of_mem hx
            have hpos : 0 < out.card := Finset.card_pos.mpr ⟨x, hx⟩
            have hpc := hp.2
            omega
        · rw [capped_support _ _ _ x (by simp [fresh, hxd]), mul_zero]
      · rw [ih, ite_eq_right hp, zero_mul]

theorem singleSurvival_bounds {R b : ℕ} (hR : 0 < R) (hb : b ≤ R) (cap k : ℕ) :
    0 ≤ singleSurvival R b cap k ∧ singleSurvival R b cap k ≤ 1 := by
  have hdiv : (0 : ℝ) ≤ ((b - k : ℕ) : ℝ) / R ∧ ((b - k : ℕ) : ℝ) / R ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_one (by exact_mod_cast hR)).mpr
      exact_mod_cast (Nat.sub_le b k).trans hb
  have hbase : 0 ≤ 1 - ((b - k : ℕ) : ℝ) / R := by linarith [hdiv.2]
  have hp : 0 ≤ (1 - ((b - k : ℕ) : ℝ) / R) ^ cap := pow_nonneg hbase _
  have hpow : (1 - ((b - k : ℕ) : ℝ) / R) ^ cap ≤ 1 :=
    pow_le_one₀ hbase (by linarith [hdiv.1])
  unfold singleSurvival
  constructor <;> linarith

theorem survival_bounds {R b : ℕ} (hR : 0 < R) (hb : b ≤ R) (cap k : ℕ) :
    0 ≤ survival R b cap k ∧ survival R b cap k ≤ 1 := by
  induction k with
  | zero => norm_num [survival]
  | succ k ih =>
    have hs := singleSurvival_bounds hR hb cap k
    constructor
    · exact mul_nonneg ih.1 hs.1
    · exact (mul_le_mul ih.2 hs.2 hs.1 (by norm_num)).trans_eq (by norm_num)

theorem choose_mul_pathFactor (R b cap k : ℕ) (hk : k ≤ b) :
    (b.choose k : ℝ) * pathFactor R b cap k = survival R b cap k := by
  induction k with
  | zero => simp [pathFactor, survival]
  | succ k ih =>
    have hk' : k ≤ b := by omega
    have hpos : (0 : ℝ) < (b - k : ℕ) := by exact_mod_cast (show 0 < b - k by omega)
    have hchoose : (b.choose (k + 1) : ℝ) * (k + 1) =
        (b.choose k : ℝ) * (b - k : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq b k
    rw [pathFactor, survival]
    calc
      _ = ((b.choose (k + 1) : ℝ) * (k + 1)) * pathFactor R b cap k *
          (singleSurvival R b cap k / (b - k : ℕ)) := by ring
      _ = ((b.choose k : ℝ) * (b - k : ℕ)) * pathFactor R b cap k *
          (singleSurvival R b cap k / (b - k : ℕ)) := by rw [hchoose]
      _ = ((b.choose k : ℝ) * pathFactor R b cap k) * singleSurvival R b cap k := by
        field_simp
      _ = _ := by rw [ih hk']

theorem sampleWeight_sum (domain : Finset α) (cap k : ℕ) (hk : k ≤ domain.card) :
    (∑ out : Finset α, sampleWeight domain cap k out) =
      survival (Fintype.card α) domain.card cap k := by
  simp_rw [sampleWeight_profile]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun out : Finset α => out ⊆ domain ∧ out.card = k) =
      domain.powersetCard k := by
    ext out
    simp
  rw [hset]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  exact choose_mul_pathFactor _ _ _ _ hk

/-- Actual capped selection law, retaining all aborted paths as `none`. -/
def distinctLaw (domain : Finset α) (cap k : ℕ) (hk : k ≤ domain.card) : Law (Option (Finset α)) where
  weight o := match o with
    | none => 1 - survival (Fintype.card α) domain.card cap k
    | some out => sampleWeight domain cap k out
  weight_nonneg o := by
    cases o with
    | none => exact sub_nonneg.mpr (survival_bounds Fintype.card_pos (Finset.card_le_univ domain) cap k).2
    | some out => exact sampleWeight_nonneg domain cap k out
  weight_sum := by
    rw [Fintype.sum_option, sampleWeight_sum domain cap k hk]
    ring

/-- The normalized successful law is exactly uniform on the `k`-subsets. -/
theorem sampleWeight_normalized (domain : Finset α) (cap k : ℕ)
    (hk : k ≤ domain.card) (out : Finset α) :
    sampleWeight domain cap k out =
      if out ∈ domain.powersetCard k then
        survival (Fintype.card α) domain.card cap k / domain.card.choose k else 0 := by
  have hc : (0 : ℝ) < domain.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have hp := choose_mul_pathFactor (Fintype.card α) domain.card cap k hk
  rw [sampleWeight_profile]
  have hfactor : pathFactor (Fintype.card α) domain.card cap k =
      survival (Fintype.card α) domain.card cap k / domain.card.choose k := by
    apply (eq_div_iff hc.ne').mpr
    nlinarith
  simp only [Finset.mem_powersetCard]
  rw [hfactor]

abbrev successfulEvent (E : Finset α → Prop) (o : Option (Finset α)) : Prop :=
  match o with
  | none => False
  | some out => E out

/-- The capped sampler preserves every event's probability up to its exact survival factor. -/
theorem distinct_event_mass (domain : Finset α) (cap k : ℕ) (hk : k ≤ domain.card)
    (E : Finset α → Prop) :
    (distinctLaw domain cap k hk).mass (successfulEvent E) =
      survival (Fintype.card α) domain.card cap k *
        (PESS.DenseAlgorithmSampling.sampleLaw domain k hk).mass (fun out => E out.val) := by
  classical
  rw [mass_eq_sum, Fintype.sum_option]
  simp only [successfulEvent, ite_false, zero_add]
  change (∑ out, if E out then sampleWeight domain cap k out else 0) = _
  simp_rw [sampleWeight_normalized domain cap k hk]
  have hs : (∑ out : Finset α, if E out then
      (if out ∈ domain.powersetCard k then
        survival (Fintype.card α) domain.card cap k / domain.card.choose k else 0) else 0) =
      ∑ out ∈ (domain.powersetCard k).filter E,
        survival (Fintype.card α) domain.card cap k / domain.card.choose k := by
    calc
      _ = ∑ out : Finset α, if out ∈ (domain.powersetCard k).filter E then
          survival (Fintype.card α) domain.card cap k / domain.card.choose k else 0 := by
        apply Finset.sum_congr rfl
        intro out _
        by_cases he : E out <;> by_cases hm : out ∈ domain.powersetCard k <;> simp [he, hm]
      _ = _ := by rw [Finset.sum_ite_mem]; simp
  rw [hs, PESS.DenseAlgorithmSampling.sample_mass]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- A finite union bound for successive aborts, derived from the actual survival product. -/
theorem survival_union_bound {R b cap k : ℕ} (hR : 0 < R) (hb : b ≤ R)
    (eps : ℝ) (_heps : 0 ≤ eps)
    (hstep : ∀ i < k, 1 - singleSurvival R b cap i ≤ eps) :
    1 - (k : ℝ) * eps ≤ survival R b cap k := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
    have hi := ih (fun i hi => hstep i (by omega))
    have hs := survival_bounds hR hb cap k
    have ht := singleSurvival_bounds hR hb cap k
    have hf : survival R b cap k * (1 - singleSurvival R b cap k) ≤ eps := by
      calc
        _ ≤ 1 * (1 - singleSurvival R b cap k) :=
          mul_le_mul_of_nonneg_right hs.2 (by linarith [ht.2])
        _ ≤ eps := by simpa using hstep k (by omega)
    simp only [survival, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- All fresh-rank trials accept at least one quarter of the padded source. -/
theorem singleSurvival_failure_bound {R b k : ℕ} (hR : 0 < R) (hb : b ≤ R)
    (hpad : R < 2 * b) (hsmall : 2 * k < b) (cap : ℕ) {i : ℕ} (hi : i < k) :
    1 - singleSurvival R b cap i ≤ (3 / 4 : ℝ) ^ cap := by
  have hib : i ≤ b := by omega
  have hnum : R ≤ 4 * (b - i) := by omega
  have hquarter : (1 : ℝ) / 4 ≤ ((b - i : ℕ) : ℝ) / R := by
    apply (le_div_iff₀ (by exact_mod_cast hR : (0 : ℝ) < R)).mpr
    have hr : (R : ℝ) ≤ 4 * ((b - i : ℕ) : ℝ) := by exact_mod_cast hnum
    linarith
  have hle : ((b - i : ℕ) : ℝ) / R ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hR)).mpr
    exact_mod_cast (Nat.sub_le b i).trans hb
  simp only [singleSurvival, sub_sub_cancel]
  exact pow_le_pow_left₀ (by linarith) (by linarith) cap

omit [DecidableEq α] in
/-- The explicit logarithmic per-selection cap loses at most `1/32` overall. -/
theorem distinct_survival_lower (domain : Finset α) (k : ℕ)
    (hpad : Fintype.card α < 2 * domain.card) (hsmall : 2 * k < domain.card) :
    (31 : ℝ) / 32 ≤ survival (Fintype.card α) domain.card (rejectionCap k) k := by
  have hu := survival_union_bound Fintype.card_pos (Finset.card_le_univ domain)
    ((3 / 4 : ℝ) ^ rejectionCap k) (by positivity)
    (fun i hi => singleSurvival_failure_bound Fintype.card_pos
      (Finset.card_le_univ domain) hpad hsmall (rejectionCap k) hi)
  have hl := rejectionCap_loss k
  have hpow : 0 ≤ (3 / 4 : ℝ) ^ rejectionCap k := by positivity
  nlinarith

/-- A useful uniform event of probability at least `q` retains at least `31q/32`. -/
theorem distinct_event_lower (domain : Finset α) (k : ℕ)
    (hpad : Fintype.card α < 2 * domain.card) (hsmall : 2 * k < domain.card)
    (E : Finset α → Prop) (q : ℝ) (hq : 0 ≤ q)
    (hE : q ≤ (PESS.DenseAlgorithmSampling.sampleLaw domain k (by omega)).mass
      (fun out => E out.val)) :
    31 / 32 * q ≤ (distinctLaw domain (rejectionCap k) k (by omega)).mass (successfulEvent E) := by
  classical
  rw [distinct_event_mass]
  exact mul_le_mul (distinct_survival_lower domain k hpad hsmall) hE hq
    (survival_bounds Fintype.card_pos (Finset.card_le_univ domain) (rejectionCap k) k).1

end

end PESS.DenseAlgorithmDistinct
