import PESS.Collision

/-!
# Exact count of overlapping collision pairs

This file establishes the combinatorial overlap coefficient in the second
moment of sampling from `K` disjoint equal fibers.  It does not assert a
quantum algorithm or runtime theorem.
-/

open scoped BigOperators

namespace PESS

section IntersectionCounting

variable {α : Type*} [DecidableEq α]

/-- The exact number of `r`-subsets meeting a distinguished subset in `j`
positions.  The bijection splits each sample into its inside and outside parts. -/
theorem card_powersetCard_inter (U e : Finset α) (he : e ⊆ U)
    (r j : ℕ) (hjr : j ≤ r) :
    ((U.powersetCard r).filter fun f => (f ∩ e).card = j).card =
      e.card.choose j * (U.card - e.card).choose (r - j) := by
  classical
  calc
    _ = ((e.powersetCard j) ×ˢ ((U \ e).powersetCard (r - j))).card := by
      apply Finset.card_bij (fun f _ => (f ∩ e, f \ e))
      · intro f hf
        obtain ⟨hf, hfe⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfU, hfr⟩ := Finset.mem_powersetCard.mp hf
        apply Finset.mem_product.mpr
        constructor
        · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hfe⟩
        · apply Finset.mem_powersetCard.mpr
          refine ⟨Finset.sdiff_subset_sdiff hfU (Finset.Subset.refl e), ?_⟩
          have hh := Finset.card_sdiff_add_card_inter f e
          change (f \ e).card = r - j
          omega
      · intro f hf g hg hfg
        have hh := congrArg (fun p : Finset α × Finset α => p.2 ∪ p.1) hfg
        simpa only [Finset.sdiff_union_inter] using hh
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨hae, haj⟩ := Finset.mem_powersetCard.mp ha
        obtain ⟨hbU, hbr⟩ := Finset.mem_powersetCard.mp hb
        have hbe : Disjoint b e := by
          apply Finset.disjoint_left.mpr
          intro x hxb hxe
          exact (Finset.mem_sdiff.mp (hbU hxb)).2 hxe
        have hab : Disjoint a b := by
          apply Finset.disjoint_left.mpr
          intro x hxa hxb
          exact (Finset.disjoint_left.mp hbe) hxb (hae hxa)
        have hint : (a ∪ b) ∩ e = a := by
          rw [Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr hae,
            Finset.disjoint_iff_inter_eq_empty.mp hbe, Finset.union_empty]
        have hdiff : (a ∪ b) \ e = b := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxa | hxb, hxe⟩
            · exact False.elim (hxe (hae hxa))
            · exact hxb
          · intro hxb
            exact ⟨Or.inr hxb, (Finset.mem_sdiff.mp (hbU hxb)).2⟩
        refine ⟨a ∪ b, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_powersetCard.mpr
            constructor
            · exact Finset.union_subset (Finset.Subset.trans hae he)
                (fun x hx => (Finset.mem_sdiff.mp (hbU hx)).1)
            · rw [Finset.card_union_of_disjoint hab, haj, hbr]
              omega
          · rw [hint, haj]
        · exact Prod.ext hint hdiff
    _ = _ := by rw [Finset.card_product, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_sdiff he]

/-- An edge has exactly `2 * (|U| - 2)` other edges sharing one endpoint. -/
theorem card_two_subsets_union_three (U e : Finset α) (he : e ⊆ U)
    (hc : e.card = 2) :
    ((U.powersetCard 2).filter fun f => (e ∪ f).card = 3).card =
      2 * (U.card - 2) := by
  have hfilt : (U.powersetCard 2).filter (fun f => (e ∪ f).card = 3) =
      (U.powersetCard 2).filter (fun f => (f ∩ e).card = 1) := by
    apply Finset.filter_congr
    intro f hf
    have hf2 := (Finset.mem_powersetCard.mp hf).2
    have hh := Finset.card_union_add_card_inter e f
    rw [Finset.inter_comm e f] at hh
    omega
  rw [hfilt, card_powersetCard_inter U e he 2 1 (by omega), hc]
  simp

end IntersectionCounting

section FiberOverlap

theorem fiberPair_union_three_iff {K h : ℕ} (e f : FiberPair K h) :
    (fiberPairPositions e ∪ fiberPairPositions f).card = 3 ↔
      e.1 = f.1 ∧ (e.2.val ∪ f.2.val).card = 3 := by
  classical
  by_cases hk : e.1 = f.1
  · have hu : fiberPairPositions e ∪ fiberPairPositions f =
        (e.2.val ∪ f.2.val).image (fun j => (e.1, j)) := by
      simp only [fiberPairPositions, Finset.image_union, hk]
    have hinj : Function.Injective (fun j : Fin h => (e.1, j)) := by
      intro x y hxy
      exact congrArg Prod.snd hxy
    rw [hu, Finset.card_image_of_injective _ hinj]
    simp [hk]
  · have hd : Disjoint (fiberPairPositions e) (fiberPairPositions f) := by
      apply Finset.disjoint_left.mpr
      intro x he hf
      have he' := (mem_fiberPairPositions e x).mp he
      have hf' := (mem_fiberPairPositions f x).mp hf
      exact hk (he'.1.symm.trans hf'.1)
    rw [Finset.card_union_of_disjoint hd, card_fiberPairPositions,
      card_fiberPairPositions]
    simp [hk]

/-- Local overlap count, including the `h < 2` vacuous cases through the
inhabited edge hypothesis. -/
theorem local_pair_overlap_count (h : ℕ) (e : {s : Finset (Fin h) // s.card = 2}) :
    (∑ f : {s : Finset (Fin h) // s.card = 2},
      if (e.val ∪ f.val).card = 3 then 1 else 0) = 2 * (h - 2) := by
  classical
  have hcount := card_two_subsets_union_three (Finset.univ : Finset (Fin h))
    e.val (Finset.subset_univ _) e.property
  -- Convert the sum over all two-subsets to the corresponding filtered finset.
  have hequiv : Fintype.card {f : {s : Finset (Fin h) // s.card = 2} //
      (e.val ∪ f.val).card = 3} =
      (((Finset.univ : Finset (Fin h)).powersetCard 2).filter fun f =>
        (e.val ∪ f).card = 3).card := by
    let equiv : {f : {s : Finset (Fin h) // s.card = 2} //
        (e.val ∪ f.val).card = 3} ≃
        ↥(((Finset.univ : Finset (Fin h)).powersetCard 2).filter fun f =>
        (e.val ∪ f).card = 3) :=
      { toFun := fun f => ⟨f.val.val, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.val.property⟩,
            f.property⟩⟩
        invFun := fun f => ⟨⟨f.val,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp f.property).1).2⟩,
          (Finset.mem_filter.mp f.property).2⟩
        left_inv := by intro f; rfl
        right_inv := by intro f; rfl }
    rw [Fintype.card_congr equiv, Fintype.card_coe]
  have hsum : (∑ f : {s : Finset (Fin h) // s.card = 2},
      if (e.val ∪ f.val).card = 3 then 1 else 0) =
      Fintype.card {f : {s : Finset (Fin h) // s.card = 2} //
        (e.val ∪ f.val).card = 3} := by
    simp [Fintype.card_subtype, Finset.sum_ite]
  rw [hsum, hequiv, hcount]
  simp

/-- Each indexed pair has precisely `2 * (h - 2)` other candidate pairs with
one common endpoint. -/
theorem fiberPair_overlap_per_edge {K h : ℕ} (e : FiberPair K h) :
    (∑ f : FiberPair K h,
      if (fiberPairPositions e ∪ fiberPairPositions f).card = 3 then 1 else 0) =
        2 * (h - 2) := by
  classical
  simp_rw [fiberPair_union_three_iff]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [ite_and]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact local_pair_overlap_count h e.2

/-- Exact coefficient of the three-position hypergeometric term in the
ordered collision-pair second moment. -/
theorem fiberPair_overlap_count (K h : ℕ) :
    (∑ e : FiberPair K h, ∑ f : FiberPair K h,
      if (fiberPairPositions e ∪ fiberPairPositions f).card = 3 then 1 else 0) =
        K * h * (h - 1) * (h - 2) := by
  classical
  simp_rw [fiberPair_overlap_per_edge]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_fiberPair]
  have hchoose : h.choose 2 * 2 = h * (h - 1) := by
    cases h with
    | zero => simp
    | succ h => simpa using (Nat.succ_mul_choose_eq h 1).symm
  calc
    K * h.choose 2 * (2 * (h - 2)) = K * (h.choose 2 * 2) * (h - 2) := by ring
    _ = K * h * (h - 1) * (h - 2) := by rw [hchoose]; ring

/-- Diagonal, one-endpoint overlap, and disjoint pairs partition all ordered
candidate-pair pairs.  This avoids assuming independence in the second moment. -/
theorem fiberPair_moment_coefficient_partition (K h : ℕ) :
    K * h.choose 2 + K * h * (h - 1) * (h - 2) +
      (∑ e : FiberPair K h, ∑ f : FiberPair K h,
        if (fiberPairPositions e ∪ fiberPairPositions f).card = 4 then 1 else 0) =
      (K * h.choose 2) ^ 2 := by
  classical
  conv_lhs => rw [← fiberPair_diagonal_count, ← fiberPair_overlap_count]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm (e f : FiberPair K h) :
      (if (fiberPairPositions e ∪ fiberPairPositions f).card = 2 then 1 else 0) +
        (if (fiberPairPositions e ∪ fiberPairPositions f).card = 3 then 1 else 0) +
        (if (fiberPairPositions e ∪ fiberPairPositions f).card = 4 then 1 else 0) =
      (1 : ℕ) := by
    rcases collision_pair_union_cases (fiberPairPositions e) (fiberPairPositions f)
      (card_fiberPairPositions e) (card_fiberPairPositions f) with h2 | h3 | h4
    · simp [h2]
    · simp [h3]
    · simp [h4]
  simp_rw [← Finset.sum_add_distrib, hterm]
  simp [card_fiberPair, pow_two]

/-- The disjoint coefficient is nonnegative because it counts actual pairs. -/
theorem fiberPair_disjoint_count (K h : ℕ) :
    (∑ e : FiberPair K h, ∑ f : FiberPair K h,
      if (fiberPairPositions e ∪ fiberPairPositions f).card = 4 then 1 else 0) =
        (K * h.choose 2) ^ 2 - K * h.choose 2 -
          K * h * (h - 1) * (h - 2) := by
  have hh := fiberPair_moment_coefficient_partition K h
  omega

/-- Every weight depending only on the number of prescribed positions splits
with the exact three combinatorial coefficients.  Taking `g s` to be the
hypergeometric sample count gives the complete second-moment numerator. -/
theorem fiberPair_union_weighted_sum (K h : ℕ) (g : ℕ → ℕ) :
    (∑ e : FiberPair K h, ∑ f : FiberPair K h,
      g (fiberPairPositions e ∪ fiberPairPositions f).card) =
        (K * h.choose 2) * g 2 +
        (K * h * (h - 1) * (h - 2)) * g 3 +
        ((K * h.choose 2) ^ 2 - K * h.choose 2 -
          K * h * (h - 1) * (h - 2)) * g 4 := by
  classical
  have hterm (e f : FiberPair K h) :
      g (fiberPairPositions e ∪ fiberPairPositions f).card =
      (if (fiberPairPositions e ∪ fiberPairPositions f).card = 2 then 1 else 0) * g 2 +
        (if (fiberPairPositions e ∪ fiberPairPositions f).card = 3 then 1 else 0) * g 3 +
        (if (fiberPairPositions e ∪ fiberPairPositions f).card = 4 then 1 else 0) * g 4 := by
    rcases collision_pair_union_cases (fiberPairPositions e) (fiberPairPositions f)
      (card_fiberPairPositions e) (card_fiberPairPositions f) with h2 | h3 | h4
    · simp [h2]
    · simp [h3]
    · simp [h4]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [fiberPair_diagonal_count, fiberPair_overlap_count, fiberPair_disjoint_count]

end FiberOverlap

section EmbeddedMoments

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The two-position event count remains exact after embedding the equal
fibers into any ambient set, which may contain arbitrarily many other positions. -/
theorem embedded_fiberPair_first_moment (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (hU : ∀ e : FiberPair K h, (fiberPairPositions e).image embedding ⊆ U) :
    (∑ S, eventMultiplicity (fixedSizeCollisionEvents U
      (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r) S) =
      (K * h.choose 2) *
        (if 2 ≤ r then (U.card - 2).choose (r - 2) else 0) := by
  rw [fixedSizeCollision_pair_first_moment U _ hU]
  · rw [card_fiberPair]
  · intro e
    rw [Finset.card_image_of_injective _ hinj, card_fiberPairPositions]

/-- Complete exact second-moment numerator for selected equal fibers inside
an arbitrary ambient population.  Its three terms include every overlap. -/
theorem embedded_fiberPair_second_moment (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (hU : ∀ e : FiberPair K h, (fiberPairPositions e).image embedding ⊆ U) :
    (∑ S, (eventMultiplicity (fixedSizeCollisionEvents U
      (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r) S) ^ 2) =
      (K * h.choose 2) *
        (if 2 ≤ r then (U.card - 2).choose (r - 2) else 0) +
      (K * h * (h - 1) * (h - 2)) *
        (if 3 ≤ r then (U.card - 3).choose (r - 3) else 0) +
      ((K * h.choose 2) ^ 2 - K * h.choose 2 -
        K * h * (h - 1) * (h - 2)) *
        (if 4 ≤ r then (U.card - 4).choose (r - 4) else 0) := by
  rw [fixedSizeCollision_second_moment U _ hU]
  simp_rw [← Finset.image_union, Finset.card_image_of_injective _ hinj]
  exact fiberPair_union_weighted_sum K h
    (fun j => if j ≤ r then (U.card - j).choose (r - j) else 0)

end EmbeddedMoments

end PESS
