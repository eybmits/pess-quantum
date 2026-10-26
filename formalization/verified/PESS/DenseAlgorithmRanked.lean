module
public import PESS.DenseAlgorithmBin
public import PESS.QuantumPaddedExecution

@[expose] public section

/-!
# Padded executable rank access to bins

A ranked bin supplies an actual decoder and its proven bijection. The dense
procedure draws power-of-two ranks, validates them, and transports every
successful collision back through that decoder. This interface does not
assume a collision oracle or any probability guarantee.
-/

namespace PESS.DenseAlgorithmRanked

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmBin
open PESS.QuantumPaddedExecution

variable {X : Type*} [DecidableEq X]

structure Ranked (domain : Finset X) where
  size : ℕ
  decode : Fin size → X
  decode_mem : ∀ r, decode r ∈ domain
  injective : Function.Injective decode
  complete : ∀ x ∈ domain, ∃ r, decode r = x

namespace Ranked

variable {domain : Finset X} (D : Ranked domain)

omit [DecidableEq X] in
theorem size_eq_card : D.size = domain.card := by
  let f : Fin D.size → domain := fun r => ⟨D.decode r, D.decode_mem r⟩
  have hf : Function.Bijective f := by
    constructor
    · intro r s h
      exact D.injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨r, hr⟩ := D.complete x.val x.property
      exact ⟨r, Subtype.ext hr⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa using hc

abbrev Rank := Fin (sourceDimension D.size)

def validRanks : Finset D.Rank := Finset.univ.filter (fun r => r.val < D.size)

omit [DecidableEq X] in
theorem size_le_dimension : D.size ≤ sourceDimension D.size := by
  by_cases hz : D.size = 0
  · simp [hz]
  · let : NeZero D.size := ⟨hz⟩
    exact (sourceDimension_bounds D.size).1

theorem validRanks_card : D.validRanks.card = D.size := by
  rw [validRanks, Fin.card_filter_val_lt]
  exact Nat.min_eq_right D.size_le_dimension

def index (r : Fin D.size) : D.Rank := ⟨r.val, lt_of_lt_of_le r.isLt D.size_le_dimension⟩

def decodePadded (r : D.Rank) : Option X :=
  if hr : r.val < D.size then some (D.decode ⟨r.val, hr⟩) else none

def rankKey (key : X → ℤ) (r : D.Rank) : ℤ :=
  if hr : r.val < D.size then key (D.decode ⟨r.val, hr⟩) else 0

theorem index_valid (r : Fin D.size) : D.index r ∈ D.validRanks := by
  simp [index, validRanks, r.isLt]

theorem decode_index (r : Fin D.size) : D.decodePadded (D.index r) = some (D.decode r) := by
  simp [decodePadded, index, r.isLt]

theorem rankKey_index (key : X → ℤ) (r : Fin D.size) :
    D.rankKey key (D.index r) = key (D.decode r) := by
  simp [rankKey, index, r.isLt]

theorem rankKey_image (key : X → ℤ) : D.validRanks.image (D.rankKey key) = domain.image key := by
  ext v
  constructor
  · rintro hv
    obtain ⟨r, hr, hv⟩ := Finset.mem_image.mp hv
    have hr' : r.val < D.size := (Finset.mem_filter.mp hr).2
    refine Finset.mem_image.mpr ⟨D.decode ⟨r.val, hr'⟩, D.decode_mem _, ?_⟩
    simpa [rankKey, hr'] using hv
  · rintro hv
    obtain ⟨x, hx, hv⟩ := Finset.mem_image.mp hv
    obtain ⟨r, rfl⟩ := D.complete x hx
    exact Finset.mem_image.mpr ⟨D.index r, D.index_valid r, (D.rankKey_index key r).trans hv⟩

theorem rank_excess (key : X → ℤ) :
    D.validRanks.card - (D.validRanks.image (D.rankKey key)).card =
      domain.card - (domain.image key).card := by
  rw [D.validRanks_card, D.rankKey_image, D.size_eq_card]

def decodePair (v : D.Rank × D.Rank) : Option (X × X) :=
  (D.decodePadded v.1).bind (fun x => (D.decodePadded v.2).map (fun y => (x, y)))

omit [DecidableEq X] in
theorem decodePair_valid (key : X → ℤ) (v : D.Rank × D.Rank)
    (hv : ValidPair (D.rankKey key) D.validRanks v) :
    ∃ w, D.decodePair v = some w ∧ ValidPair key domain w := by
  have h1 : v.1.val < D.size := (Finset.mem_filter.mp hv.1).2
  have h2 : v.2.val < D.size := (Finset.mem_filter.mp hv.2.1).2
  let r : Fin D.size := ⟨v.1.val, h1⟩
  let s : Fin D.size := ⟨v.2.val, h2⟩
  refine ⟨(D.decode r, D.decode s), ?_, D.decode_mem r, D.decode_mem s, ?_, ?_⟩
  · simp [decodePair, decodePadded, h1, h2, r, s]
  · intro heq
    have hrs := D.injective heq
    apply hv.2.2.1
    exact Fin.ext (congrArg (fun z : Fin D.size => z.val) hrs)
  · simpa [rankKey, h1, h2, r, s] using hv.2.2.2

/-- Relabel decoded inputs through an explicit bijection. -/
def mapEquiv {Y : Type*} [DecidableEq Y] (e : X ≃ Y) : Ranked (domain.image e) where
  size := D.size
  decode i := e (D.decode i)
  decode_mem i := Finset.mem_image.mpr ⟨D.decode i, D.decode_mem i, rfl⟩
  injective := e.injective.comp D.injective
  complete y hy := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, rfl⟩ := D.complete x hx
    exact ⟨i, rfl⟩

/-- Changing a proof of the exact domain has no runtime operation. -/
def castDomain {target : Finset X} (h : domain = target) : Ranked target := h ▸ D

/-- The empty decoder is total on its empty rank type. -/
def empty (X : Type*) [DecidableEq X] : Ranked (∅ : Finset X) where
  size := 0
  decode := Fin.elim0
  decode_mem i := Fin.elim0 i
  injective := fun i => Fin.elim0 i
  complete x hx := False.elim (Finset.notMem_empty x hx)

section Algorithm

variable [Fintype X]

noncomputable def attempt (key : X → ℤ) (k B numerator denominator : ℕ) : Law (Option (X × X)) :=
  mapLaw (binAttempt (D.rankKey key) D.validRanks k B numerator denominator)
    (fun o => o.bind D.decodePair)

/-- Decoding the output preserves the complete success probability. -/
theorem attempt_success_eq (key : X → ℤ) (k B numerator denominator : ℕ) :
    success (D.attempt key k B numerator denominator) =
      success (binAttempt (D.rankKey key) D.validRanks k B numerator denominator) := by
  apply mapOption_success
  intro v hv
  apply binAttempt_output_valid
  intro hvalid
  obtain ⟨w, hw, _⟩ := D.decodePair_valid key v hvalid
  simp [hv] at hw

/-- Every transported output is a genuine collision among actual decoded inputs. -/
theorem attempt_output_valid (key : X → ℤ) (k B numerator denominator : ℕ)
    (w : X × X) (hbad : ¬ValidPair key domain w) :
    (D.attempt key k B numerator denominator).weight (some w) = 0 := by
  apply map_weight_zero_of_support
  intro o ho
  cases o with
  | none => simp at ho
  | some v =>
    apply binAttempt_output_valid
    intro hv
    obtain ⟨w', hw', hvalid⟩ := D.decodePair_valid key v hv
    change D.decodePair v = some w at ho
    have heq : w' = w := Option.some.inj (hw'.symm.trans ho)
    exact hbad (heq ▸ hvalid)

/-- The rank instantiation needs only actual size and excess bounds. -/
theorem attempt_success (key : X → ℤ) (k B numerator denominator : ℕ)
    (hBsource : 2 * domain.card ≤ B) (hn : 0 < numerator) (hd : 0 < denominator)
    (Bbin K : ℝ) (hK : 0 < K) (hBbin : (domain.card : ℝ) ≤ Bbin)
    (hF : K ≤ (domain.card - (domain.image key).card : ℕ))
    (hbudget : 8 * Bbin ≤ (k : ℝ) * K)
    (hthreshold : (numerator : ℝ) / denominator ≤ (k : ℝ) * K / (2 * Bbin)) :
    (31 : ℝ) / 256 ≤ success (D.attempt key k B numerator denominator) := by
  have hsize : 0 < D.size := by
    rw [D.size_eq_card]
    have hFpos : (0 : ℝ) < (domain.card - (domain.image key).card : ℕ) := hK.trans_le hF
    exact (Nat.sub_pos_iff_lt.mp (by exact_mod_cast hFpos)).trans_le' (Nat.zero_le _)
  let : NeZero D.size := ⟨hsize.ne'⟩
  have hpad := (sourceDimension_bounds D.size).2
  rw [D.attempt_success_eq]
  apply binAttempt_success (D.rankKey key) D.validRanks k
    (by simpa [validRanks_card] using hpad) B numerator denominator
    (by simpa only [Fintype.card_fin] using hpad.le.trans (by simpa [D.size_eq_card] using hBsource))
    hn hd Bbin K hK
  · simpa [D.validRanks_card, D.size_eq_card] using hBbin
  · simpa [D.rank_excess key] using hF
  · exact hbudget
  · exact hthreshold

end Algorithm
end Ranked
end PESS.DenseAlgorithmRanked
