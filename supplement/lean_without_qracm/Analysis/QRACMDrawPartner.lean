import Analysis.QRACMDrawOccupancy
import PESS.DenseAlgorithmBin

/-!
# Partner search in one good residue bin of Lemma 5.3

The tape records the actual capped-search outcomes, including failures.
The partner predicate reads a decoded input and uses the existing checked
sorted dictionary of the retained draws.
-/

namespace PESS.QRACMDraw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmSampling
open DenseAlgorithmBin SearchExecution SearchBudget

noncomputable section

variable {X A : Type} [Fintype X] [Fintype A] [LinearOrder X] [DecidableEq A]
variable [Nonempty X] [Nonempty A]

/-- Retain each input once and ignore failed draws. -/
def sampleInputs (read : A → Option X) (addresses : Finset (Option A)) : Finset X :=
  addresses.biUnion fun o =>
    match o.bind read with
    | none => ∅
    | some x => {x}

omit [Fintype X] [Fintype A] [DecidableEq A] [Nonempty X] [Nonempty A] in
theorem sampleInputs_mem (read : A → Option X) {addresses : Finset (Option A)}
    {o : Option A} {x : X} (ho : o ∈ addresses) (hx : o.bind read = some x) :
    x ∈ sampleInputs read addresses := by
  apply Finset.mem_biUnion.mpr
  exact ⟨o, ho, by simp only [hx, Finset.mem_singleton]⟩

/-- Each witnessed first endpoint has a different address returning its mate. -/
def FixedPartners (key : X → ℤ) (read : A → Option X)
    (witnesses : Finset (Option A)) (mate : Option A → A) : Prop :=
  Set.InjOn mate (↑witnesses : Set (Option A)) ∧ ∀ o ∈ witnesses,
    ∃ x y, o.bind read = some x ∧ read (mate o) = some y ∧
      x ≠ y ∧ key x = key y

def partnerRecover (key : X → ℤ) (read : A → Option X)
    (sample : Finset X) (a : A) : Option (X × X) :=
  (read a).bind (recoverPrepared key Finset.univ (prepareSample key sample))

/-- The scan returns an internal collision before starting the coherent
search. The latter uses the existing capped quantum search and validates
its decoded output against the stored dictionary. -/
def partnerAfterDraws (key : X → ℤ) (read : A → Option X) (sample : Finset X)
    (numerator denominator : ℕ) : Law (Option (X × X)) :=
  match (prepareSample key sample).collision with
  | some z => pureLaw (some z)
  | none =>
    let f := partnerRecover key read sample
    let cap := rationalCap (Fintype.card A) numerator denominator
    mapLaw (searchLaw (fun a => (f a).isSome) cap) (fun o => o.bind f)

omit [Nonempty X] [Nonempty A] in
theorem partner_marks (key : X → ℤ) (read : A → Option X)
    (witnesses addresses : Finset (Option A)) (mate : Option A → A)
    (hfix : FixedPartners key read witnesses mate)
    (hno : (prepareSample key (sampleInputs read addresses)).collision = none) :
    (addresses ∩ witnesses).card ≤
      markedCount (fun a => (partnerRecover key read (sampleInputs read addresses) a).isSome) := by
  let W := addresses ∩ witnesses
  have hinj : Set.InjOn mate (↑W : Set (Option A)) := by
    intro x hx y hy he
    exact hfix.1 (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 he
  calc
    W.card = (W.image mate).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hoDrawn, hoWitness⟩ := Finset.mem_inter.mp ho
      obtain ⟨x, y, hx, hy, hne, hkey⟩ := hfix.2 o hoWitness
      have hsample := sampleInputs_mem read hoDrawn hx
      have hrecover := recover_pair key Finset.univ (sampleInputs read addresses) hno
        y x (Finset.mem_univ _) hsample hne.symm hkey
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [partnerRecover, hy, Option.bind_some]
      rw [← recover, hrecover]
      rfl

omit [DecidableEq A] [Nonempty X] in
theorem partnerAfterDraws_sound (key : X → ℤ) (read : A → Option X) (sample : Finset X)
    (numerator denominator : ℕ) {z : X × X} (hz : ¬ (z.1 ≠ z.2 ∧ key z.1 = key z.2)) :
    (partnerAfterDraws key read sample numerator denominator).weight (some z) = 0 := by
  classical
  unfold partnerAfterDraws
  cases hc : (prepareSample key sample).collision with
  | some pair =>
    have hv := prepareSample_sound key sample pair.1 pair.2 hc
    have hne : pair ≠ z := by intro h; subst z; exact hz ⟨hv.2.2.1, hv.2.2.2⟩
    simp [pureLaw, hne]
  | none =>
    apply map_weight_zero
    intro o ho
    cases o with
    | none => simp at ho
    | some a =>
      change partnerRecover key read sample a = some z at ho
      obtain ⟨y, _, hy⟩ := Option.bind_eq_some_iff.mp ho
      have hv := recover_sound key Finset.univ sample hc (Finset.subset_univ _) y z hy
      exact hz ⟨hv.2.2.1, hv.2.2.2⟩

omit [Nonempty X] in
/-- Sufficient distinct witnessed pairs make the continuation succeed with
probability at least one quarter. -/
theorem partnerAfterDraws_success (key : X → ℤ) (read : A → Option X)
    (witnesses addresses : Finset (Option A)) (mate : Option A → A)
    (hfix : FixedPartners key read witnesses mate) (numerator denominator : ℕ)
    (hn : 0 < numerator) (hd : 0 < denominator)
    (hseen : (numerator : ℝ) / denominator ≤ (addresses ∩ witnesses).card) :
    (1 : ℝ) / 4 ≤ success
      (partnerAfterDraws key read (sampleInputs read addresses) numerator denominator) := by
  let sample := sampleInputs read addresses
  unfold partnerAfterDraws
  change _ ≤ success (match (prepareSample key sample).collision with
    | some z => pureLaw (some z)
    | none => let f := partnerRecover key read sample
              let cap := rationalCap (Fintype.card A) numerator denominator
              mapLaw (searchLaw (fun a => (f a).isSome) cap) (fun o => o.bind f))
  cases hc : (prepareSample key sample).collision with
  | some pair => norm_num [hc, pure_success]
  | none =>
    let f := partnerRecover key read sample
    have hmarks : (numerator : ℝ) / denominator ≤
        markedCount (fun a => (f a).isSome) :=
      hseen.trans (by exact_mod_cast partner_marks key read witnesses addresses mate hfix hc)
    have hdom : (numerator : ℝ) / denominator ≤ Fintype.card A :=
      hmarks.trans (by exact_mod_cast markedCount_le (fun a => (f a).isSome))
    have hlarge : numerator ≤ Fintype.card A * denominator := by
      exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < denominator)).mp hdom
    rw [recovered_success]
    exact rational_search_success _ _ _ _ le_rfl hn hd hlarge hmarks

/-- Short measured address draws followed by the scan and capped partner
search. Independent draws retain the failure mass of the search primitive. -/
def partnerAttempt (key : X → ℤ) (read : A → Option X) (T drawCap M P Δ : ℕ) :
    Law (Option (X × X)) :=
  let draw := searchLaw (fun a => (read a).isSome) drawCap
  bindLaw (tapeLaw draw T) fun t =>
    partnerAfterDraws key read (sampleInputs read (observed t)) (T * Δ) (4096 * P ^ 2 * M)

omit [Nonempty X] in
theorem partnerAttempt_sound (key : X → ℤ) (read : A → Option X) (T drawCap M P Δ : ℕ)
    {z : X × X} (hz : ¬ (z.1 ≠ z.2 ∧ key z.1 = key z.2)) :
    (partnerAttempt key read T drawCap M P Δ).weight (some z) = 0 := by
  simp [partnerAttempt, bindLaw, partnerAfterDraws_sound key read _ _ _ hz]

omit [Nonempty X] in
/-- In a good residue bin, the concentration bound and the verified
collision search give a success probability of at least `5/36`.
The good-bin event and single-run search weight come from the earlier
stages of the manuscript's low-pair-count case. -/
theorem partnerAttempt_success (key : X → ℤ) (read : A → Option X)
    (witnesses : Finset (Option A)) (mate : Option A → A)
    (hfix : FixedPartners key read witnesses mate) (T drawCap M P K Δ : ℕ)
    (hP : 0 < P) (hM : 0 < M) (hK : 0 < K) (hT : T * K ≤ M)
    (hsize : (Δ : ℝ) / (64 * K) ≤ witnesses.card)
    (hscale : 4096 * P ^ 2 * M ≤ T * Δ)
    (ρ : ℝ) (hρ : (K : ℝ) / (8 * P ^ 2 * M) ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hweight : ∀ a ∈ witnesses, (searchLaw (fun a => (read a).isSome) drawCap).weight a = ρ) :
    (5 : ℝ) / 36 ≤ success (partnerAttempt key read T drawCap M P Δ) := by
  classical
  let draw := searchLaw (fun a => (read a).isSome) drawCap
  let p := tapeLaw draw T
  let good := fun t : Tape (Option A) T =>
    (T : ℝ) * Δ / (4096 * P ^ 2 * M) ≤ hits witnesses (observed t)
  let cont := fun t : Tape (Option A) T =>
    partnerAfterDraws key read (sampleInputs read (observed t)) (T * Δ) (4096 * P ^ 2 * M)
  have hscalePos : 0 < 4096 * P ^ 2 * M := by positivity
  have hm : (5 : ℝ) / 9 ≤ p.mass good := by
    apply manuscript_witness_threshold draw witnesses T
      (P := (P : ℝ)) (M := (M : ℝ)) (K := (K : ℝ)) (Δ := (Δ : ℝ)) (ρ := ρ)
    · exact_mod_cast (show 1 ≤ P by omega)
    · exact_mod_cast hM
    · exact_mod_cast hK
    · exact_mod_cast hT
    · exact hsize
    · exact_mod_cast hscale
    · exact hρ
    · exact hρ₁
    · exact hweight
  have hcont (t : Tape (Option A) T) (ht : good t) : (1 : ℝ) / 4 ≤ success (cont t) := by
    apply partnerAfterDraws_success key read witnesses (observed t) mate hfix
      (T * Δ) (4096 * P ^ 2 * M) (lt_of_lt_of_le hscalePos hscale) hscalePos
    change (T : ℝ) * Δ / (4096 * P ^ 2 * M) ≤ hits witnesses (observed t) at ht
    rw [hits_eq_card] at ht
    exact_mod_cast ht
  change (5 : ℝ) / 36 ≤ success (bindLaw p cont)
  rw [bind_success]
  have hpoint (t : Tape (Option A) T) :
      (1 : ℝ) / 4 * (if good t then 1 else 0) ≤ success (cont t) := by
    by_cases ht : good t
    · simpa [ht] using hcont t ht
    · simpa [ht] using success_nonneg (cont t)
  have hp := p.expect_mono hpoint
  rw [p.expect_mul_const] at hp
  change (1 : ℝ) / 4 * p.mass good ≤ _ at hp
  linarith

omit [DecidableEq A] in
/-- The validated marked outcomes of the padded quantum search have equal
weight. Padding and explicit failure do not change this symmetry. -/
theorem marked_weights_equal (p : A → Bool) (cap : ℕ)
    {a b : A} (ha : p a = true) (hb : p b = true) :
    (searchLaw p cap).weight (some a) = (searchLaw p cap).weight (some b) := by
  have hm (x : A) (hx : p x = true) : searchMark p (index x, 0) = true := by
    simp [searchMark, index_valid, decode_index, hx]
  have hpos : 0 < QuantumAmplification.markedMass (searchMark p) uniformSource :=
    (by positivity : 0 < 1 / (64 * (Fintype.card A : ℝ))).trans_le
      (uniform_marked_lower p ⟨a, ha⟩)
  have hlt : QuantumAmplification.markedMass (searchMark p) uniformSource < 1 :=
    (uniform_marked_le_quarter p).trans_lt (by norm_num)
  change cappedOutputWeight p cap a = cappedOutputWeight p cap b
  simp only [cappedOutputWeight, ha, hb, ↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [QuantumAmplification.run_marked_amplitude uniformSource _ uniformSource_mass hpos hlt j _ (hm a ha),
    QuantumAmplification.run_marked_amplitude uniformSource _ uniformSource_mass hpos hlt j _ (hm b hb)]
  simp only [Complex.normSq_mul, uniformSource_normSq]

omit [Nonempty X] in
/-- It suffices to establish the single-run lower bound for one successful
address. The equal weights of all witness addresses follow from the
quantum execution. -/
theorem partnerAttempt_success_of_weight (key : X → ℤ) (read : A → Option X)
    (witnesses : Finset (Option A)) (mate : Option A → A)
    (hfix : FixedPartners key read witnesses mate) (T drawCap M P K Δ : ℕ)
    (hP : 0 < P) (hM : 0 < M) (hK : 0 < K) (hT : T * K ≤ M)
    (hsize : (Δ : ℝ) / (64 * K) ≤ witnesses.card)
    (hscale : 4096 * P ^ 2 * M ≤ T * Δ)
    (a₀ : A) (ha₀ : (read a₀).isSome = true)
    (hlower : (K : ℝ) / (8 * P ^ 2 * M) ≤
      (searchLaw (fun a => (read a).isSome) drawCap).weight (some a₀)) :
    (5 : ℝ) / 36 ≤ success (partnerAttempt key read T drawCap M P Δ) := by
  let draw := searchLaw (fun a => (read a).isSome) drawCap
  have hupper : draw.weight (some a₀) ≤ 1 :=
    (Finset.single_le_sum (f := draw.weight) (fun a _ => draw.weight_nonneg a)
      (Finset.mem_univ _)).trans_eq draw.weight_sum
  refine partnerAttempt_success key read witnesses mate hfix T drawCap M P K Δ hP hM hK hT
    hsize hscale (draw.weight (some a₀)) hlower hupper ?_
  intro o ho
  obtain ⟨x, y, hx, hy, hne, hkey⟩ := hfix.2 o ho
  cases o with
  | none => simp at hx
  | some a =>
    have ha : (read a).isSome = true := by simp [show read a = some x from hx]
    exact marked_weights_equal _ drawCap ha ha₀

end
end PESS.QRACMDraw
