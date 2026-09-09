import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

/-!
# Exact finite collision moments

This file verifies the finite counting and second-moment bridge used by the
PESS draft.  An index `i` names a candidate collision pair, and `E i` is the
finite set of samples containing that pair.  The second moment sums *all*
ordered pairs of events, including overlapping collision pairs.

This file does not formalize the quantum walk, its implementation, or a
complexity theorem.  Nor does it postulate those as axioms.
-/

open scoped BigOperators

namespace PESS

section FiniteEvents

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  [DecidableEq Ω]

/-- Number of candidate collision events witnessed by a sample. -/
def eventMultiplicity (E : ι → Finset Ω) (x : Ω) : ℕ :=
  ∑ i, if x ∈ E i then 1 else 0

/-- Samples containing at least one candidate collision. -/
def collisionSamples (E : ι → Finset Ω) : Finset Ω :=
  Finset.univ.filter fun x => ∃ i, x ∈ E i

theorem eventMultiplicity_eq_zero_of_not_mem
    (E : ι → Finset Ω) (x : Ω) (hx : x ∉ collisionSamples E) :
    eventMultiplicity E x = 0 := by
  have hn : ∀ i, x ∉ E i := by
    simpa [collisionSamples] using hx
  simp [eventMultiplicity, hn]

/-- Exact first moment, before division by the sample-space cardinality. -/
theorem sum_eventMultiplicity (E : ι → Finset Ω) :
    (∑ x, eventMultiplicity E x) = ∑ i, (E i).card := by
  simp only [eventMultiplicity]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.sum_ite]

/-- Exact second moment.  No independence or disjointness is assumed. -/
theorem sum_eventMultiplicity_sq (E : ι → Finset Ω) :
    (∑ x, (eventMultiplicity E x) ^ 2) =
      ∑ i, ∑ j, (E i ∩ E j).card := by
  have hind (x : Ω) (i j : ι) :
      ((if x ∈ E i then 1 else 0) : ℕ) * (if x ∈ E j then 1 else 0) =
        if x ∈ E i ∩ E j then 1 else 0 := by
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [hi, hj]
  simp only [eventMultiplicity, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hind]
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp

/-- The rigorous counting form of the second-moment method for collisions. -/
theorem collision_second_moment (E : ι → Finset Ω) :
    (∑ i, (E i).card) ^ 2 ≤
      (collisionSamples E).card * (∑ i, ∑ j, (E i ∩ E j).card) := by
  let indicator : Ω → ℕ := fun x => if x ∈ collisionSamples E then 1 else 0
  have hprod (x : Ω) : indicator x * eventMultiplicity E x =
      eventMultiplicity E x := by
    by_cases hx : x ∈ collisionSamples E
    · simp [indicator, hx]
    · simp [indicator, hx, eventMultiplicity_eq_zero_of_not_mem E x hx]
  have hsq : (∑ x, (indicator x) ^ 2) = (collisionSamples E).card := by
    simp [indicator, Finset.sum_ite]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ indicator
    (eventMultiplicity E)
  simp only [hprod, hsq] at h
  simpa only [sum_eventMultiplicity, sum_eventMultiplicity_sq] using h

/-- Normalize the actual event counts by an arbitrary positive sample count.
For fixed-size subset sampling, set `D = choose(B,r)`, even if `Ω` contains
additional samples on which every event is false.  Thus this theorem does not
accidentally normalize by the number of *all* subsets. -/
theorem normalized_collision_second_moment (E : ι → Finset Ω)
    (D : ℝ) (hD : 0 < D) :
    (((∑ i, (E i).card : ℕ) : ℝ) / D) ^ 2 ≤
      (((collisionSamples E).card : ℝ) / D) *
        (((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ) / D) := by
  have hc : (((∑ i, (E i).card : ℕ) : ℝ) ^ 2) ≤
      ((collisionSamples E).card : ℝ) *
        ((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ) := by
    exact_mod_cast collision_second_moment E
  have hh := div_le_div_of_nonneg_right hc (le_of_lt (pow_pos hD 2))
  simpa only [div_pow, pow_two, mul_div_mul_comm] using hh

/-- Rational-form event probability bound for uniform finite sampling. -/
theorem collision_probability_lower_bound (E : ι → Finset Ω)
    (hΩ : 0 < Fintype.card Ω)
    (hM : 0 < ∑ i, ∑ j, (E i ∩ E j).card) :
    ((∑ i, (E i).card : ℕ) : ℝ) ^ 2 /
        ((Fintype.card Ω : ℝ) * ((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ)) ≤
      ((collisionSamples E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hc : (((∑ i, (E i).card : ℕ) : ℝ) ^ 2) ≤
      ((collisionSamples E).card : ℝ) *
        ((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ) := by
    exact_mod_cast collision_second_moment E
  have hΩr : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have hMr : (0 : ℝ) < ((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ) := by
    exact_mod_cast hM
  apply (div_le_iff₀ (mul_pos hΩr hMr)).2
  calc
    _ ≤ ((collisionSamples E).card : ℝ) *
        ((∑ i, ∑ j, (E i ∩ E j).card : ℕ) : ℝ) := hc
    _ = _ := by field_simp [ne_of_gt hΩr]; ring

end FiniteEvents

section FixedSizeSampling

variable {α : Type*} [DecidableEq α]

/-- Number of fixed-size samples containing a prescribed set of positions.
This proves the exact hypergeometric counting factor by an explicit bijection,
including the case where the prescribed set is larger than the sample. -/
theorem card_samples_containing (U e : Finset α) (he : e ⊆ U) (r : ℕ) :
    ((U.powersetCard r).filter fun S => e ⊆ S).card =
      if e.card ≤ r then (U.card - e.card).choose (r - e.card) else 0 := by
  classical
  by_cases her : e.card ≤ r
  · rw [if_pos her]
    calc
      _ = ((U \ e).powersetCard (r - e.card)).card := by
        apply Finset.card_bij (fun S _ => S \ e)
        · intro S hS
          obtain ⟨hS, heS⟩ := Finset.mem_filter.mp hS
          obtain ⟨hSU, hSr⟩ := Finset.mem_powersetCard.mp hS
          apply Finset.mem_powersetCard.mpr
          exact ⟨Finset.sdiff_subset_sdiff hSU (Finset.Subset.refl e),
            by rw [Finset.card_sdiff heS, hSr]⟩
        · intro S hS T hT hST
          have heS : e ⊆ S := (Finset.mem_filter.mp hS).2
          have heT : e ⊆ T := (Finset.mem_filter.mp hT).2
          have hu := congrArg (fun X : Finset α => X ∪ e) hST
          simpa [Finset.sdiff_union_of_subset heS,
            Finset.sdiff_union_of_subset heT] using hu
        · intro T hT
          obtain ⟨hTU, hTr⟩ := Finset.mem_powersetCard.mp hT
          have hd : Disjoint T e := by
            apply Finset.disjoint_left.mpr
            intro x hxT hxe
            exact (Finset.mem_sdiff.mp (hTU hxT)).2 hxe
          refine ⟨T ∪ e, ?_, ?_⟩
          · apply Finset.mem_filter.mpr
            constructor
            · apply Finset.mem_powersetCard.mpr
              constructor
              · exact Finset.union_subset
                  (fun x hx => (Finset.mem_sdiff.mp (hTU hx)).1) he
              · rw [Finset.card_union_of_disjoint hd, hTr]
                omega
            · exact Finset.subset_union_right
          · rw [Finset.union_sdiff_self, Finset.sdiff_eq_self_of_disjoint hd]
      _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff he]
  · rw [if_neg her]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro S hS
    obtain ⟨hS, heS⟩ := Finset.mem_filter.mp hS
    have hSr := (Finset.mem_powersetCard.mp hS).2
    exact her (hSr ▸ Finset.card_le_card heS)

/-- Two candidate-pair events intersect exactly when their union is sampled.
Thus overlapping pairs use three prescribed positions, not four. -/
theorem sample_event_intersection (samples : Finset (Finset α)) (e f : Finset α) :
    (samples.filter fun S => e ⊆ S) ∩ (samples.filter fun S => f ⊆ S) =
      samples.filter fun S => e ∪ f ⊆ S := by
  ext S
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.union_subset_iff]
  tauto

/-- The three cases used in the collision moment expansion are exhaustive. -/
theorem collision_pair_union_cases (e f : Finset α)
    (he : e.card = 2) (hf : f.card = 2) :
    (e ∪ f).card = 2 ∨ (e ∪ f).card = 3 ∨ (e ∪ f).card = 4 := by
  have hlo : e.card ≤ (e ∪ f).card :=
    Finset.card_le_card Finset.subset_union_left
  have hhi : (e ∪ f).card ≤ e.card + f.card := Finset.card_union_le e f
  omega

theorem collision_pair_union_eq_two_iff (e f : Finset α)
    (he : e.card = 2) (hf : f.card = 2) :
    (e ∪ f).card = 2 ↔ e = f := by
  constructor
  · intro hu
    have heU : e = e ∪ f := Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)
    have hfU : f = e ∪ f := Finset.eq_of_subset_of_card_le
      Finset.subset_union_right (by omega)
    exact heU.trans hfU.symm
  · rintro rfl
    simpa using he

end FixedSizeSampling

section HypergeometricRatios

/-- The exact binomial/falling-factorial identity underlying inclusion
probabilities.  The zero case `r < j` is included. -/
theorem containment_count_mul_descFactorial (B r j : ℕ) (hr : r ≤ B) :
    (if j ≤ r then (B - j).choose (r - j) else 0) * B.descFactorial j =
      B.choose r * r.descFactorial j := by
  by_cases hj : j ≤ r
  · rw [if_pos hj, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hm := Nat.choose_mul hr hj
    calc
      _ = j.factorial * (B.choose j * (B - j).choose (r - j)) := by ring
      _ = j.factorial * (B.choose r * r.choose j) := by rw [hm]
      _ = _ := by ring
  · rw [if_neg hj, zero_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero]

/-- The normalized containment count is precisely the falling-factorial
inclusion probability, with every denominator proved nonzero. -/
theorem containment_probability_eq_descFactorial
    (B r j : ℕ) (hr : r ≤ B) (hjB : j ≤ B) :
    ((if j ≤ r then (B - j).choose (r - j) else 0 : ℕ) : ℝ) /
        (B.choose r : ℝ) =
      (r.descFactorial j : ℝ) / (B.descFactorial j : ℝ) := by
  have hchoose : (B.choose r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hr).ne'
  have hdesc : (B.descFactorial j : ℝ) ≠ 0 := by
    have hn : B.descFactorial j ≠ 0 := by
      intro hz
      exact (not_lt_of_ge hjB) (Nat.descFactorial_eq_zero_iff_lt.mp hz)
    exact_mod_cast hn
  apply (div_eq_div_iff hchoose hdesc).mpr
  have hm := containment_count_mul_descFactorial B r j hr
  exact_mod_cast hm.trans (Nat.mul_comm _ _)

theorem cast_descFactorial_two (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  by_cases hn : 1 ≤ n
  · rw [show 2 = 1 + 1 from rfl, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    ring
  · have hz : n = 0 := by omega
    subst n
    simp [Nat.descFactorial]

theorem cast_descFactorial_three (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  by_cases hn : 2 ≤ n
  · rw [show 3 = 2 + 1 from rfl, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub hn, cast_descFactorial_two]
    push_cast
    ring
  · have hz : n = 0 ∨ n = 1 := by omega
    rcases hz with rfl | rfl <;> simp [Nat.descFactorial]

theorem cast_descFactorial_four (n : ℕ) :
    (n.descFactorial 4 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  by_cases hn : 3 ≤ n
  · rw [show 4 = 3 + 1 from rfl, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub hn, cast_descFactorial_three]
    push_cast
    ring
  · have hz : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hz with rfl | rfl | rfl <;> simp [Nat.descFactorial]

end HypergeometricRatios

section ExplicitCollisionMoments

variable {α ι : Type*} [Fintype α] [Fintype ι]
  [DecidableEq α]

/-- The event that a fixed-size sample contains a specified collision pair. -/
def fixedSizeCollisionEvents (U : Finset α) (edges : ι → Finset α)
    (r : ℕ) : ι → Finset (Finset α) :=
  fun i => (U.powersetCard r).filter fun S => edges i ⊆ S

/-- Exact first collision moment for uniform fixed-size subset sampling.
The displayed count must be divided by `U.card.choose r` to obtain expectation. -/
theorem fixedSizeCollision_first_moment
    (U : Finset α) (edges : ι → Finset α) (he : ∀ i, edges i ⊆ U) (r : ℕ) :
    (∑ S, eventMultiplicity (fixedSizeCollisionEvents U edges r) S) =
      ∑ i, if (edges i).card ≤ r then
        (U.card - (edges i).card).choose (r - (edges i).card) else 0 := by
  rw [sum_eventMultiplicity]
  apply Finset.sum_congr rfl
  intro i hi
  exact card_samples_containing U (edges i) (he i) r

/-- Exact second collision moment, with each overlap's true cardinality.
No replacement of overlapping pairs by independent pairs is made. -/
theorem fixedSizeCollision_second_moment
    (U : Finset α) (edges : ι → Finset α) (he : ∀ i, edges i ⊆ U) (r : ℕ) :
    (∑ S, (eventMultiplicity (fixedSizeCollisionEvents U edges r) S) ^ 2) =
      ∑ i, ∑ j, if (edges i ∪ edges j).card ≤ r then
        (U.card - (edges i ∪ edges j).card).choose
          (r - (edges i ∪ edges j).card) else 0 := by
  rw [sum_eventMultiplicity_sq]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change ((U.powersetCard r).filter (fun S => edges i ⊆ S) ∩
    (U.powersetCard r).filter (fun S => edges j ⊆ S)).card = _
  rw [sample_event_intersection]
  exact card_samples_containing U (edges i ∪ edges j)
    (Finset.union_subset (he i) (he j)) r

/-- For actual two-position collision pairs the first moment has its usual
single hypergeometric factor. -/
theorem fixedSizeCollision_pair_first_moment
    (U : Finset α) (edges : ι → Finset α) (he : ∀ i, edges i ⊆ U)
    (hc : ∀ i, (edges i).card = 2) (r : ℕ) :
    (∑ S, eventMultiplicity (fixedSizeCollisionEvents U edges r) S) =
      Fintype.card ι *
        (if 2 ≤ r then (U.card - 2).choose (r - 2) else 0) := by
  rw [fixedSizeCollision_first_moment U edges he r]
  simp_rw [hc]
  simp

end ExplicitCollisionMoments

section EqualFibers

/-- Candidate collision pairs in `K` disjoint fibers of size `h`. -/
abbrev FiberPair (K h : ℕ) := Fin K × {e : Finset (Fin h) // e.card = 2}

/-- Exact number of distinct candidate-pair indices. -/
theorem card_fiberPair (K h : ℕ) :
    Fintype.card (FiberPair K h) = K * h.choose 2 := by
  simp [FiberPair, Fintype.card_finset_len]

/-- Concrete positions belonging to a candidate pair. -/
def fiberPairPositions {K h : ℕ} (e : FiberPair K h) : Finset (Fin K × Fin h) :=
  e.2.val.image fun j => (e.1, j)

theorem card_fiberPairPositions {K h : ℕ} (e : FiberPair K h) :
    (fiberPairPositions e).card = 2 := by
  rw [fiberPairPositions, Finset.card_image_of_injective]
  · exact e.2.property
  · intro x y hxy
    exact congrArg Prod.snd hxy

theorem mem_fiberPairPositions {K h : ℕ} (e : FiberPair K h)
    (x : Fin K × Fin h) :
    x ∈ fiberPairPositions e ↔ x.1 = e.1 ∧ x.2 ∈ e.2.val := by
  simp only [fiberPairPositions, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hx⟩
    subst x
    exact ⟨rfl, hj⟩
  · rintro ⟨hk, hj⟩
    refine ⟨x.2, hj, ?_⟩
    exact Prod.ext hk.symm rfl

/-- Different fiber-pair indices represent different concrete collision pairs. -/
theorem fiberPairPositions_injective {K h : ℕ} :
    Function.Injective (@fiberPairPositions K h) := by
  intro e f hef
  have hpos : 0 < e.2.val.card := by rw [e.2.property]; decide
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have he : (e.1, j) ∈ fiberPairPositions e :=
    (mem_fiberPairPositions e (e.1, j)).mpr ⟨rfl, hj⟩
  have hf : (e.1, j) ∈ fiberPairPositions f := hef ▸ he
  have hk : e.1 = f.1 := ((mem_fiberPairPositions f (e.1, j)).mp hf).1
  have hv : e.2.val = f.2.val := by
    ext a
    have hp : ((e.1, a) ∈ fiberPairPositions e) ↔
        ((e.1, a) ∈ fiberPairPositions f) := by rw [hef]
    simpa [mem_fiberPairPositions, hk] using hp
  exact Prod.ext hk (Subtype.ext hv)

/-- Exact diagonal contribution in the ordered collision-pair expansion. -/
theorem fiberPair_diagonal_count (K h : ℕ) :
    (∑ e : FiberPair K h, ∑ f : FiberPair K h,
      if (fiberPairPositions e ∪ fiberPairPositions f).card = 2 then 1 else 0) =
        K * h.choose 2 := by
  have heq (e f : FiberPair K h) :
      (fiberPairPositions e ∪ fiberPairPositions f).card = 2 ↔ e = f := by
    rw [collision_pair_union_eq_two_iff _ _
      (card_fiberPairPositions e) (card_fiberPairPositions f)]
    exact fiberPairPositions_injective.eq_iff
  simp_rw [heq]
  simp [card_fiberPair]

end EqualFibers

end PESS
