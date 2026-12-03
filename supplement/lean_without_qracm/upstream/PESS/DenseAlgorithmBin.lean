module
public import PESS.DenseAlgorithmDistinct
public import PESS.DenseAlgorithmLaw
public import PESS.SortedDictionary
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# An executed dense-bin collision procedure

A sampled set is sorted once into the checked fixed dictionary. An adjacent
collision is returned immediately. Otherwise the actual capped quantum
search marks exactly the outside partners found by fixed binary lookup.
The search cap is executable natural arithmetic from `SearchBudget`.
-/

namespace PESS.DenseAlgorithmBin

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmDistinct
open PESS.SortedDictionary

noncomputable section

variable {X : Type*} [Fintype X] [LinearOrder X] [Nonempty X]

def prepareSample (key : X → ℤ) (sample : Finset X) : Prepared X :=
  prepare key (sample.sort (· ≤ ·))

omit [Fintype X] [Nonempty X] in
theorem prepareSample_sound (key : X → ℤ) (sample : Finset X) (x y : X)
    (h : (prepareSample key sample).collision = some (x, y)) :
    x ∈ sample ∧ y ∈ sample ∧ x ≠ y ∧ key x = key y := by
  have hs := prepare_sound key (sample.sort (· ≤ ·)) (sample.sort_nodup _) x y h
  simpa only [Finset.mem_sort] using hs

omit [Fintype X] [Nonempty X] in
theorem sample_lookup (key : X → ℤ) (sample : Finset X)
    (h : (prepareSample key sample).collision = none) (k : ℤ) (x : X) :
    lookup key (prepareSample key sample) k = some x ↔ x ∈ sample ∧ key x = k := by
  simpa only [prepareSample, Finset.mem_sort] using lookup_correct key (sample.sort (· ≤ ·)) h k x

omit [Fintype X] [Nonempty X] in
theorem sample_injective (key : X → ℤ) (sample : Finset X)
    (h : (prepareSample key sample).collision = none) : Set.InjOn key (↑sample : Set X) := by
  intro x hx y hy hxy
  have hxlookup := (sample_lookup key sample h (key x) x).mpr ⟨hx, rfl⟩
  have hylookup := (sample_lookup key sample h (key x) y).mpr ⟨hy, hxy.symm⟩
  exact Option.some.inj (hxlookup.symm.trans hylookup)

/-- A query receives the already materialized table; it never sorts or constructs one. -/
def recoverPrepared (key : X → ℤ) (domain : Finset X) (table : Prepared X) (x : X) : Option (X × X) :=
  if x ∈ domain then
    (lookup key table (key x)).bind
      (fun y => if x = y then none else some (x, y))
  else none

/-- Extensional specification used to connect table membership to the sampled set. -/
def recover (key : X → ℤ) (domain sample : Finset X) (x : X) : Option (X × X) :=
  recoverPrepared key domain (prepareSample key sample) x

omit [Fintype X] [Nonempty X] in
theorem recover_pair (key : X → ℤ) (domain sample : Finset X)
    (h : (prepareSample key sample).collision = none) (x y : X)
    (hxd : x ∈ domain) (hy : y ∈ sample) (hne : x ≠ y) (hk : key y = key x) :
    recover key domain sample x = some (x, y) := by
  rw [recover, recoverPrepared, ite_eq_left hxd, (sample_lookup key sample h _ y).mpr ⟨hy, hk⟩]
  simp [hne]

omit [Fintype X] [Nonempty X] in
theorem recover_sound (key : X → ℤ) (domain sample : Finset X)
    (h : (prepareSample key sample).collision = none) (hsub : sample ⊆ domain)
    (x : X) (v : X × X) (hv : recover key domain sample x = some v) :
    v.1 ∈ domain ∧ v.2 ∈ domain ∧ v.1 ≠ v.2 ∧ key v.1 = key v.2 := by
  by_cases hxd : x ∈ domain
  · rw [recover, recoverPrepared, ite_eq_left hxd] at hv
    obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
    have hyinfo := (sample_lookup key sample h _ y).mp hy
    by_cases hne : x = y
    · simp [hne] at hv
    · have hv' : (x, y) = v := by simpa [hne] using hv
      subst v
      exact ⟨hxd, hsub hyinfo.1, hne, hyinfo.2.symm⟩
  · simp [recover, recoverPrepared, hxd] at hv

omit [Fintype X] [Nonempty X] in
/-- The actual lookup-based predicate marks exactly distinct outside partners. -/
theorem recover_isSome (key : X → ℤ) (domain sample : Finset X)
    (h : (prepareSample key sample).collision = none) (x : X) :
    (recover key domain sample x).isSome = true ↔
      x ∈ PESS.SamplePartners.outsidePartners key domain sample := by
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    by_cases hxd : x ∈ domain
    · rw [recover, recoverPrepared, ite_eq_left hxd] at hv
      obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
      have hyinfo := (sample_lookup key sample h _ y).mp hy
      by_cases hxy : x = y
      · simp [hxy] at hv
      · apply Finset.mem_filter.mpr
        refine ⟨hxd, ?_, ?_⟩
        · intro hxs
          exact hxy (sample_injective key sample h hxs hyinfo.1 hyinfo.2.symm)
        · exact Finset.mem_image.mpr ⟨y, hyinfo.1, hyinfo.2⟩
    · simp [recover, recoverPrepared, hxd] at hv
  · intro hx
    obtain ⟨hxd, hxs, himage⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hk⟩ := Finset.mem_image.mp himage
    have hne : x ≠ y := by intro hxy; exact hxs (hxy ▸ hy)
    rw [recover_pair key domain sample h x y hxd hy hne hk]
    rfl

omit [Nonempty X] in
theorem markedCount_eq_partners (key : X → ℤ) (domain sample : Finset X)
    (h : (prepareSample key sample).collision = none) :
    SearchExecution.markedCount (fun x => (recover key domain sample x).isSome) =
      (PESS.SamplePartners.outsidePartners key domain sample).card := by
  unfold SearchExecution.markedCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, recover_isSome key domain sample h]

/-- The actual continuation after a sample: scan, or capped search plus recovery. -/
def afterSample (key : X → ℤ) (domain sample : Finset X)
    (B numerator denominator : ℕ) : Law (Option (X × X)) :=
  let table := prepareSample key sample
  match table.collision with
  | some pair => pureLaw (some pair)
  | none =>
      mapLaw
        (searchLaw (fun x => (recoverPrepared key domain table x).isSome)
          (SearchBudget.rationalCap B numerator denominator))
        (fun o => o.bind (recoverPrepared key domain table))

/-- The cached implementation has the previously analyzed lookup predicate. -/
theorem afterSample_eq (key : X → ℤ) (domain sample : Finset X)
    (B numerator denominator : ℕ) :
    afterSample key domain sample B numerator denominator =
      match (prepareSample key sample).collision with
      | some pair => pureLaw (some pair)
      | none => mapLaw (searchLaw (fun x => (recover key domain sample x).isSome)
          (SearchBudget.rationalCap B numerator denominator))
          (fun o => o.bind (recover key domain sample)) := rfl

abbrev internalCollision (key : X → ℤ) (sample : Finset X) : Prop :=
  ∃ x ∈ sample, ∃ y ∈ sample, x ≠ y ∧ key x = key y

/-- The continuation succeeds with probability at least 1/4 on every useful sample. -/
theorem afterSample_success (key : X → ℤ) (domain sample : Finset X)
    (B numerator denominator : ℕ) (hB : Fintype.card X ≤ B)
    (hn : 0 < numerator) (hd : 0 < denominator)
    (huseful : internalCollision key sample ∨
      (numerator : ℝ) / denominator ≤ (PESS.SamplePartners.outsidePartners key domain sample).card) :
    (1 : ℝ) / 4 ≤ success (afterSample key domain sample B numerator denominator) := by
  cases hc : (prepareSample key sample).collision with
  | some pair => norm_num [afterSample_eq, hc, pure_success]
  | none =>
    have hmarks : (numerator : ℝ) / denominator ≤
        (PESS.SamplePartners.outsidePartners key domain sample).card := by
      rcases huseful with hcoll | hpartners
      · obtain ⟨x, hx, y, hy, hxy, hk⟩ := hcoll
        exact (hxy (sample_injective key sample hc hx hy hk)).elim
      · exact hpartners
    have hnumB : (numerator : ℝ) / denominator ≤ B :=
      hmarks.trans (by exact_mod_cast (Finset.card_le_univ _).trans hB)
    have hlarge : numerator ≤ B * denominator := by
      exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < denominator)).mp hnumB
    simp only [afterSample_eq, hc]
    rw [recovered_success]
    apply SearchBudget.rational_search_success _ B numerator denominator hB hn hd hlarge
    rwa [markedCount_eq_partners key domain sample hc]

/-- All capped sample draws, followed by the explicit scan/search continuation. -/
def sampleAttempt (key : X → ℤ) (domain : Finset X) (k : ℕ) (hk : k ≤ domain.card)
    (B numerator denominator : ℕ) : Law (Option (X × X)) :=
  bindLaw (distinctLaw domain (PESS.DenseAlgorithmRejection.rejectionCap k) k hk)
    (fun o => match o with
      | none => pureLaw none
      | some sample => afterSample key domain sample B numerator denominator)

/-- The composed actual sampling and quantum procedure succeeds with constant probability. -/
theorem sampleAttempt_success (key : X → ℤ) (domain : Finset X) (k : ℕ)
    (hpad : Fintype.card X < 2 * domain.card) (hsmall : 2 * k < domain.card)
    (B numerator denominator : ℕ) (hBsource : Fintype.card X ≤ B)
    (hn : 0 < numerator) (hd : 0 < denominator)
    (Bbin K : ℝ) (hK : 0 < K) (hBbin : (domain.card : ℝ) ≤ Bbin)
    (hF : K ≤ (domain.card - (domain.image key).card : ℕ))
    (hbudget : 8 * Bbin ≤ (k : ℝ) * K)
    (hthreshold : (numerator : ℝ) / denominator ≤ (k : ℝ) * K / (2 * Bbin)) :
    (31 : ℝ) / 256 ≤ success (sampleAttempt key domain k (by omega) B numerator denominator) := by
  classical
  let E : Finset X → Prop := fun sample => internalCollision key sample ∨
    (numerator : ℝ) / denominator ≤ (PESS.SamplePartners.outsidePartners key domain sample).card
  have hE : (1 : ℝ) / 2 ≤
      (PESS.DenseAlgorithmSampling.sampleLaw domain k (by omega)).mass (fun s => E s.val) := by
    refine (PESS.DenseAlgorithmSampling.useful_sample_from_excess key domain k (by omega)
      Bbin K hK hBbin hF hbudget).trans ?_
    apply PESS.DenseAlgorithmSampling.mass_mono
    intro s hs
    exact hs.imp id (fun h => hthreshold.trans h)
  have hm := distinct_event_lower domain k hpad hsmall E (1 / 2) (by norm_num) hE
  have hpoint (o : Option (Finset X)) :
      (1 : ℝ) / 4 * (if successfulEvent E o then (1 : ℝ) else 0) ≤
        success (match o with
          | none => pureLaw (none : Option (X × X))
          | some sample => afterSample key domain sample B numerator denominator) := by
    cases o with
    | none => simp [successfulEvent, pure_success]
    | some sample =>
      by_cases he : E sample
      · simp only [successfulEvent, he, ite_true, mul_one]
        exact afterSample_success key domain sample B numerator denominator hBsource hn hd he
      · simp only [successfulEvent, he, ite_false, mul_zero]
        exact success_nonneg _
  have hex := (distinctLaw domain (PESS.DenseAlgorithmRejection.rejectionCap k) k (by omega)).expect_mono hpoint
  rw [Law.expect_mul_const] at hex
  change (1 : ℝ) / 4 *
      (distinctLaw domain (PESS.DenseAlgorithmRejection.rejectionCap k) k (by omega)).mass
        (successfulEvent E) ≤ _ at hex
  rw [sampleAttempt, bind_success]
  nlinarith

omit [Nonempty X] in
/-- Enumeration is an actual sorted scan and succeeds whenever the finite bin has excess. -/
theorem enumeration_success (key : X → ℤ) (domain : Finset X)
    (hF : 0 < domain.card - (domain.image key).card) :
    success (pureLaw (prepareSample key domain).collision) = 1 := by
  cases hc : (prepareSample key domain).collision with
  | some pair => simp [pure_success]
  | none =>
    have heq := Finset.card_image_of_injOn (sample_injective key domain hc)
    omega

/-- Bins with at most twice the sample budget are enumerated; larger bins are sampled. -/
def binAttempt (key : X → ℤ) (domain : Finset X) (k B numerator denominator : ℕ) :
    Law (Option (X × X)) :=
  if hs : 2 * k < domain.card then sampleAttempt key domain k (by omega) B numerator denominator
  else pureLaw (prepareSample key domain).collision

/-- Both branches of the concrete bin procedure have the same constant guarantee. -/
theorem binAttempt_success (key : X → ℤ) (domain : Finset X) (k : ℕ)
    (hpad : Fintype.card X < 2 * domain.card)
    (B numerator denominator : ℕ) (hBsource : Fintype.card X ≤ B)
    (hn : 0 < numerator) (hd : 0 < denominator)
    (Bbin K : ℝ) (hK : 0 < K) (hBbin : (domain.card : ℝ) ≤ Bbin)
    (hF : K ≤ (domain.card - (domain.image key).card : ℕ))
    (hbudget : 8 * Bbin ≤ (k : ℝ) * K)
    (hthreshold : (numerator : ℝ) / denominator ≤ (k : ℝ) * K / (2 * Bbin)) :
    (31 : ℝ) / 256 ≤ success (binAttempt key domain k B numerator denominator) := by
  by_cases hs : 2 * k < domain.card
  · rw [binAttempt, dite_eq_left hs]
    exact sampleAttempt_success key domain k hpad hs B numerator denominator hBsource hn hd
      Bbin K hK hBbin hF hbudget hthreshold
  · rw [binAttempt, dite_eq_right hs, enumeration_success]
    · norm_num
    · exact_mod_cast (hK.trans_le hF)

abbrev ValidPair (key : X → ℤ) (domain : Finset X) (v : X × X) : Prop :=
  v.1 ∈ domain ∧ v.2 ∈ domain ∧ v.1 ≠ v.2 ∧ key v.1 = key v.2

/-- Every continuation output is a genuine collision, even with a wrong search cap. -/
theorem afterSample_output_valid (key : X → ℤ) (domain sample : Finset X)
    (hsub : sample ⊆ domain) (B numerator denominator : ℕ) (v : X × X)
    (hbad : ¬ValidPair key domain v) :
    (afterSample key domain sample B numerator denominator).weight (some v) = 0 := by
  cases hc : (prepareSample key sample).collision with
  | some pair =>
    have hp := prepareSample_sound key sample pair.1 pair.2 hc
    have hne : pair ≠ v := by
      intro hv
      apply hbad
      rw [← hv]
      exact ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
    simp [afterSample_eq, hc, pureLaw, hne]
  | none =>
    simp only [afterSample_eq, hc]
    apply map_weight_zero
    intro o ho
    cases o with
    | none => simp at ho
    | some x =>
      exact hbad (recover_sound key domain sample hc hsub x v ho)

/-- Aborted sampling and invalid set states cannot produce an output. -/
theorem sampleAttempt_output_valid (key : X → ℤ) (domain : Finset X)
    (k : ℕ) (hk : k ≤ domain.card) (B numerator denominator : ℕ) (v : X × X)
    (hbad : ¬ValidPair key domain v) :
    (sampleAttempt key domain k hk B numerator denominator).weight (some v) = 0 := by
  unfold sampleAttempt bindLaw
  apply Finset.sum_eq_zero
  intro o _
  cases o with
  | none => simp [pureLaw]
  | some sample =>
    by_cases hsub : sample ⊆ domain
    · rw [afterSample_output_valid key domain sample hsub B numerator denominator v hbad, mul_zero]
    · change sampleWeight domain _ k sample * _ = 0
      rw [sampleWeight_profile]
      simp [hsub]

/-- The complete bin attempt never returns a false collision, regardless of guessed parameters. -/
theorem binAttempt_output_valid (key : X → ℤ) (domain : Finset X)
    (k B numerator denominator : ℕ) (v : X × X) (hbad : ¬ValidPair key domain v) :
    (binAttempt key domain k B numerator denominator).weight (some v) = 0 := by
  by_cases hs : 2 * k < domain.card
  · rw [binAttempt, dite_eq_left hs]
    exact sampleAttempt_output_valid key domain k (by omega) B numerator denominator v hbad
  · rw [binAttempt, dite_eq_right hs]
    cases hc : (prepareSample key domain).collision with
    | none => simp [pureLaw]
    | some pair =>
      have hp := prepareSample_sound key domain pair.1 pair.2 hc
      have hne : pair ≠ v := by intro hv; apply hbad; rwa [← hv]
      simp [pureLaw, hne]

end

end PESS.DenseAlgorithmBin
