import PESS.DenseAlgorithmLaw
import PESS.DenseAlgorithmRejection
import PESS.DenseAlgorithmSampling

/-!
# Direct address search in Lemma 5.3

Each covered second endpoint of an ordered collision pair produces a separate
mark in the product of inputs and addresses. This analyzes measured search on
a random table at the decoder interface. Coverage concerns a single input
and requires no independence between table entries.
-/

namespace PESS.QRACMDraw

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmSampling SearchBudget SearchExecution

noncomputable section

variable {X A Ω : Type} [Fintype X] [Fintype A] [Fintype Ω]
variable [DecidableEq X]

/-- Every ordered pair of distinct inputs with equal key. -/
def orderedPairs (key : X → ℤ) : Finset (X × X) :=
  Finset.univ.filter fun z => z.1 ≠ z.2 ∧ key z.1 = key z.2

/-- The decoder returns this input at some address for its integer key. -/
def covered (key : X → ℤ) (read : ℤ → A → Option X) (x : X) : Prop :=
  ∃ a, read (key x) a = some x

def coveredPairs (key : X → ℤ) (read : ℤ → A → Option X) : Finset (X × X) := by
  classical
  exact (orderedPairs key).filter fun z => covered key read z.2

/-- Validation also makes every search output sound for malformed tables. -/
def directRecover (key : X → ℤ) (read : ℤ → A → Option X) (z : X × A) :
    Option (X × X) :=
  (read (key z.1) z.2).bind fun y =>
    if z.1 ≠ y ∧ key z.1 = key y then some (z.1, y) else none

def directMark (key : X → ℤ) (read : ℤ → A → Option X) (z : X × A) : Bool :=
  (directRecover key read z).isSome

omit [Fintype A] in
theorem directRecover_sound (key : X → ℤ) (read : ℤ → A → Option X)
    {z : X × A} {w : X × X} (hw : directRecover key read z = some w) :
    w ∈ orderedPairs key := by
  obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp hw
  by_cases valid : z.1 ≠ y ∧ key z.1 = key y
  · have eq : (z.1, y) = w := by simpa [valid] using h
    rw [← eq]
    simpa [orderedPairs] using valid
  · simp [valid] at h

theorem mem_orderedPairs (key : X → ℤ) (z : X × X) :
    z ∈ orderedPairs key ↔ z.1 ≠ z.2 ∧ key z.1 = key z.2 := by
  simp [orderedPairs]

omit [Fintype A] in
theorem mem_coveredPairs (key : X → ℤ) (read : ℤ → A → Option X) (z : X × X) :
    z ∈ coveredPairs key read ↔ z ∈ orderedPairs key ∧ covered key read z.2 := by
  classical
  simp [coveredPairs]

/-- Different ordered pairs cannot mark the same input/address slot. -/
theorem coveredPairs_card_le_marks (key : X → ℤ) (read : ℤ → A → Option X) :
    (coveredPairs key read).card ≤ markedCount (directMark key read) := by
  classical
  have hr (z : coveredPairs key read) : covered key read z.val.2 :=
    ((mem_coveredPairs key read z.val).mp z.property).2
  have hp (z : coveredPairs key read) : z.val.1 ≠ z.val.2 ∧ key z.val.1 = key z.val.2 :=
    (mem_orderedPairs key z.val).mp ((mem_coveredPairs key read z.val).mp z.property).1
  let addr (z : coveredPairs key read) := (hr z).choose
  have hread (z : coveredPairs key read) : read (key z.val.1) (addr z) = some z.val.2 := by
    rw [(hp z).2]
    exact (hr z).choose_spec
  let f (z : coveredPairs key read) :
      {w // w ∈ Finset.univ.filter (fun w : X × A => directMark key read w = true)} :=
    ⟨(z.val.1, addr z), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold directMark directRecover
      dsimp only [Prod.fst, Prod.snd]
      rw [hread z]
      simp [(hp z).1, (hp z).2]⟩
  have hf : Function.Injective f := by
    intro x y heq
    have hw : (x.val.1, addr x) = (y.val.1, addr y) := congrArg Subtype.val heq
    have h₁ := congrArg Prod.fst hw
    have h₂ := congrArg Prod.snd hw
    have hreadEq := hread x
    change x.val.1 = y.val.1 at h₁
    change addr x = addr y at h₂
    rw [h₁, h₂, hread y] at hreadEq
    exact Subtype.ext (Prod.ext h₁ (Option.some.inj hreadEq).symm)
  simpa only [Fintype.card_coe, markedCount] using Fintype.card_le_of_injective f hf

omit [Fintype A] in
/-- A quarter miss probability per input gives at least half the ordered
pairs with probability at least a half over the common table. -/
theorem half_pairs_covered (key : X → ℤ) (read : Ω → ℤ → A → Option X)
    (p : Law Ω) (hpos : 0 < (orderedPairs key).card)
    (hmiss : ∀ x, p.mass (fun w => ¬ covered key (read w) x) ≤ 1 / 4) :
    (1 : ℝ) / 2 ≤ p.mass (fun w =>
      ((orderedPairs key).card : ℝ) / 2 ≤ (coveredPairs key (read w)).card) := by
  classical
  let C := orderedPairs key
  let missed (w : Ω) : Finset (X × X) := C.filter fun z => ¬ covered key (read w) z.2
  let count (w : Ω) : ℝ := hits C (missed w)
  have hcount (w : Ω) : count w = (C.card : ℝ) - (coveredPairs key (read w)).card := by
    have hsubset : missed w ∩ C = missed w :=
      Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
    rw [show count w = hits C (missed w) from rfl, hits_eq_card, hsubset]
    have htotal : (coveredPairs key (read w)).card + (missed w).card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun z => covered key (read w) z.2)
    have hcast : ((coveredPairs key (read w)).card : ℝ) + (missed w).card = C.card := by
      exact_mod_cast htotal
    linarith
  have hmean : p.expect count ≤ (C.card : ℝ) / 4 := by
    change p.expect (fun w => hits C (missed w)) ≤ _
    rw [expect_hits]
    calc
      _ ≤ ∑ _z ∈ C, (1 : ℝ) / 4 := by
        apply Finset.sum_le_sum
        intro z hz
        simpa [missed, hz] using hmiss z.2
      _ = _ := by simp [div_eq_mul_inv]
  have hnonneg (w : Ω) : 0 ≤ count w := by
    change 0 ≤ hits C (missed w)
    rw [hits_eq_card]
    positivity
  have hbound := (p.threshold_mul_mass_le count hnonneg ((C.card : ℝ) / 2)).trans hmean
  have hpos' : (0 : ℝ) < C.card := by exact_mod_cast hpos
  have hle : p.mass (fun w => (C.card : ℝ) / 2 < count w) ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (C.card : ℝ) / 2)).mp
    nlinarith only [hbound]
  have hbad : (fun w => (C.card : ℝ) / 2 < count w) =
      (fun w => ¬ (C.card : ℝ) / 2 ≤ (coveredPairs key (read w)).card) := by
    funext w
    rw [hcount, not_le]
    apply propext
    constructor <;> intro h <;> linarith
  rw [hbad, DenseAlgorithmRejection.mass_complement] at hle
  change (1 : ℝ) / 2 ≤ p.mass (fun w =>
    (C.card : ℝ) / 2 ≤ (coveredPairs key (read w)).card)
  linarith

def directCap (M B K Δ : ℕ) : ℕ :=
  rationalCap (M * B) (Δ ^ 2) (8 * K)

/-- The manuscript's high-pair-count case implies the direct-search
threshold, using twice the number of fixed pairs as an upper bound on the
promised excess. -/
theorem direct_threshold (C D K Δ : ℕ) (hlarge : D ^ 2 < C * K) (hΔ : Δ ≤ 2 * D) :
    (Δ : ℝ) ^ 2 ≤ 4 * (K : ℝ) * C := by
  have hlarge' : (D : ℝ) ^ 2 < C * K := by exact_mod_cast hlarge
  have hΔ' : (Δ : ℝ) ≤ 2 * D := by exact_mod_cast hΔ
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (Δ : ℝ)) hΔ' 2
  nlinarith only [hlarge', hsq]

variable [Nonempty X] [Nonempty A]

/-- The measured search and exact validation on one constructed table. -/
def directOnTable (key : X → ℤ) (read : ℤ → A → Option X) (cap : ℕ) :
    Law (Option (X × X)) :=
  mapLaw (searchLaw (directMark key read) cap) (fun o => o.bind (directRecover key read))

theorem directOnTable_sound (key : X → ℤ) (read : ℤ → A → Option X) (cap : ℕ)
    {z : X × X} (hz : z ∉ orderedPairs key) :
    (directOnTable key read cap).weight (some z) = 0 := by
  unfold directOnTable
  apply map_weight_zero
  intro o ho
  cases o with
  | none => simp at ho
  | some a => exact hz (directRecover_sound key read ho)

/-- Every returned pair is valid, including on trials with a bad table. -/
theorem direct_sound (key : X → ℤ) (read : Ω → ℤ → A → Option X)
    (p : Law Ω) (cap : ℕ) {z : X × X} (hz : z ∉ orderedPairs key) :
    (bindLaw p fun w => directOnTable key (read w) cap).weight (some z) = 0 := by
  simp [bindLaw, directOnTable_sound key _ cap hz]

/-- Case 1 of Lemma 5.3, conditional on the pointwise table guarantee.
The cap uses only the supplied surplus lower bound; the true pair count
is used only to establish the success probability. -/
theorem direct_success (key : X → ℤ) (read : Ω → ℤ → A → Option X)
    (p : Law Ω) (K Δ : ℕ) (hK : 0 < K) (hΔ : 0 < Δ)
    (hdense : (Δ : ℝ) ^ 2 ≤ 4 * (K : ℝ) * (orderedPairs key).card)
    (hmiss : ∀ x, p.mass (fun w => ¬ covered key (read w) x) ≤ 1 / 4) :
    let cap := directCap (Fintype.card X) (Fintype.card A) K Δ
    (1 : ℝ) / 8 ≤ success (bindLaw p fun w => directOnTable key (read w) cap) := by
  classical
  let M := Fintype.card X
  let B := Fintype.card A
  let good := fun w => ((orderedPairs key).card : ℝ) / 2 ≤ (coveredPairs key (read w)).card
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hC : 0 < (orderedPairs key).card := by
    by_contra hn
    have hzero : (orderedPairs key).card = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hdense
    nlinarith only [hdense, sq_pos_of_pos hΔ']
  have hgood : (1 : ℝ) / 2 ≤ p.mass good := half_pairs_covered key read p hC hmiss
  have hscale : (Δ : ℝ) ^ 2 / (8 * K) ≤ ((orderedPairs key).card : ℝ) / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * K)).2
    convert hdense using 1
    ring
  let cap := directCap M B K Δ
  have hrun (w : Ω) (hw : good w) :
      (1 : ℝ) / 4 ≤ success (directOnTable key (read w) cap) := by
    have hm : (Δ : ℝ) ^ 2 / (8 * K) ≤ markedCount (directMark key (read w)) :=
      (hscale.trans hw).trans (by exact_mod_cast coveredPairs_card_le_marks key (read w))
    have hdomain : (Δ : ℝ) ^ 2 / (8 * K) ≤ (M * B : ℕ) := by
      apply hm.trans
      have h := markedCount_le (directMark key (read w))
      rw [Fintype.card_prod] at h
      exact_mod_cast h
    have hlarge : Δ ^ 2 ≤ M * B * (8 * K) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * K)).mp hdomain
      exact_mod_cast h
    unfold directOnTable directMark
    rw [recovered_success]
    apply rational_search_success _ (M * B) (Δ ^ 2) (8 * K)
      (by simp [M, B]) (by positivity) (by positivity) hlarge
    change (↑(Δ ^ 2 : ℕ) : ℝ) / ↑(8 * K : ℕ) ≤
      markedCount (directMark key (read w))
    exact_mod_cast hm
  change (1 : ℝ) / 8 ≤ success (bindLaw p fun w => directOnTable key (read w) cap)
  rw [bind_success]
  have hpoint (w : Ω) : (1 : ℝ) / 4 * (if good w then 1 else 0) ≤
      success (directOnTable key (read w) cap) := by
    by_cases hw : good w
    · simpa [hw] using hrun w hw
    · simpa [hw] using success_nonneg (directOnTable key (read w) cap)
  have he := p.expect_mono hpoint
  rw [p.expect_mul_const] at he
  change (1 : ℝ) / 4 * p.mass good ≤ _ at he
  linarith

/-- The bound remains valid for unsuccessful trials, so both manuscript
branches may be run without knowing which pair-count regime applies. -/
theorem directCap_le (M B K Δ : ℕ) (hΔ : 0 < Δ) :
    (directCap M B K Δ : ℝ) ≤
      4 * Real.sqrt ((M : ℝ) * B * (8 * K)) / Δ + 4 := by
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h := rationalCap_upper (M * B) (Δ ^ 2) (8 * K) (by positivity)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg hΔ'.le] at h
  simpa only [directCap, mul_div_assoc] using h

/-- Substituting the table address bound yields the manuscript's
`2^(d/2) M / Δ` cap, up to the factor `4 √(8P)` and rounding. -/
theorem directCap_table (M B K Δ R : ℕ) (P : ℝ) (hP : 0 ≤ P) (hK : 0 < K) (hΔ : 0 < Δ)
    (hB : (B : ℝ) ≤ P * R * M / K) :
    (directCap M B K Δ : ℝ) ≤
      4 * Real.sqrt (8 * P * R) * M / Δ + 4 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hr := (le_div_iff₀ hKr).mp hB
  have hprod := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 8 * M by positivity)
  have hsq : (M : ℝ) * B * (8 * K) ≤ (8 * P * R) * (M : ℝ) ^ 2 := by
    nlinarith only [hprod]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (x := 8 * P * R) (by positivity), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by positivity)] at hroot
  apply (directCap_le M B K Δ hΔ).trans
  apply add_le_add_left
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 4))
    (show (0 : ℝ) ≤ Δ by positivity)
  simpa only [mul_assoc] using hscaled

end
end PESS.QRACMDraw
