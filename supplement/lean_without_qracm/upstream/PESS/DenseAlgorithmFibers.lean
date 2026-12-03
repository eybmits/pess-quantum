module
public import PESS.PrimeHashList
public import PESS.CarryCore

@[expose] public section

/-!
# Concrete input fibers and prime bins

This file connects the representation profile and hash moments to actual
finite input domains. Hashing is constant on every full integer-key fiber;
therefore a bin's count and excess are exactly the weighted quantities used
by the good-bin moment theorem.
-/

namespace PESS.DenseAlgorithmFibers

open scoped BigOperators
open PESS.DenseBin

noncomputable section

variable {X T : Type*} [DecidableEq X] [DecidableEq T]

abbrev Keys (key : X → ℤ) (domain : Finset X) := ↥(domain.image key)

def count (key : X → ℤ) (domain : Finset X) (v : ℤ) : ℕ :=
  (domain.filter (fun x => key x = v)).card

def profile (key : X → ℤ) (domain : Finset X) (v : Keys key domain) : ℕ :=
  count key domain v.val

omit [DecidableEq X] in
theorem count_pos (key : X → ℤ) (domain : Finset X) (v : Keys key domain) :
    0 < profile key domain v := by
  obtain ⟨x, hx, hv⟩ := Finset.mem_image.mp v.property
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hv⟩⟩

omit [DecidableEq X] in
theorem population_eq_card (key : X → ℤ) (domain : Finset X) :
    PESS.ExcessProfile.population (profile key domain) = domain.card := by
  rw [PESS.ExcessProfile.population]
  change (∑ v : Keys key domain, count key domain v.val) = _
  rw [Finset.sum_coe_sort]
  exact (Finset.card_eq_sum_card_image key domain).symm

omit [DecidableEq X] in
theorem excess_eq_card_sub (key : X → ℤ) (domain : Finset X) :
    PESS.ExcessProfile.excess (profile key domain) = domain.card - (domain.image key).card := by
  rw [PESS.ExcessProfile.excess]
  change (∑ v : Keys key domain, (count key domain v.val - 1)) = _
  rw [Finset.sum_coe_sort (domain.image key) (fun v => count key domain v - 1)]
  exact (PESS.CarryCore.excess_eq_sum_fiber_excess key domain).symm

def binDomain (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) : Finset X :=
  domain.filter (fun x => hash (key x) = t)

omit [DecidableEq X] in
theorem binDomain_subset (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    binDomain key domain hash t ⊆ domain := Finset.filter_subset _ _

omit [DecidableEq X] in
theorem binDomain_image (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    (binDomain key domain hash t).image key = (domain.image key).filter (fun v => hash v = t) := by
  ext v
  simp only [Finset.mem_image, binDomain, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, hv⟩
    exact ⟨⟨x, hx, hv⟩, hv ▸ ht⟩
  · rintro ⟨⟨x, hx, hv⟩, ht⟩
    exact ⟨x, ⟨hx, hv ▸ ht⟩, hv⟩

omit [DecidableEq X] in
theorem binDomain_fiber (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) (v : ℤ) :
    (binDomain key domain hash t).filter (fun x => key x = v) =
      if hash v = t then domain.filter (fun x => key x = v) else ∅ := by
  ext x
  by_cases ht : hash v = t
  · simp only [binDomain, Finset.mem_filter, ht, ite_true]
    constructor
    · rintro ⟨⟨hx, _⟩, hv⟩; exact ⟨hx, hv⟩
    · rintro ⟨hx, hv⟩; exact ⟨⟨hx, by rw [hv]; exact ht⟩, hv⟩
  · simp only [ite_eq_right ht, Finset.notMem_empty, iff_false]
    rintro hx
    simp only [binDomain, Finset.mem_filter] at hx
    obtain ⟨⟨_, hhash⟩, hv⟩ := hx
    exact ht (hv ▸ hhash)

theorem binDomain_card (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    (binDomain key domain hash t).card =
      ∑ v ∈ domain.image key, if hash v = t then count key domain v else 0 := by
  have hmap : (↑(binDomain key domain hash t) : Set X).MapsTo key (domain.image key) := by
    intro x hx
    exact Finset.mem_image.mpr ⟨x, binDomain_subset key domain hash t hx, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro v _
  rw [binDomain_fiber]
  split_ifs <;> simp [count]

theorem binDomain_excess (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    (binDomain key domain hash t).card - ((binDomain key domain hash t).image key).card =
      ∑ v ∈ domain.image key, if hash v = t then (count key domain v - 1) else 0 := by
  change PESS.CarryCore.excess key (binDomain key domain hash t) = _
  rw [PESS.CarryCore.excess_eq_sum_fiber_excess, binDomain_image, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ht : hash v = t
  · rw [ite_eq_left ht, ite_eq_left ht, binDomain_fiber, ite_eq_left ht]
    rfl
  · simp [ht]

variable [Fintype T]

omit [Fintype T] in
theorem count_bin_eq_card (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    PESS.HashMoments.bin (fun v : Keys key domain => hash v.val)
      (fun v => (profile key domain v : ℝ)) t = (binDomain key domain hash t).card := by
  classical
  let f : ℤ → ℝ := fun v => if hash v = t then (count key domain v : ℝ) else 0
  calc
    _ = ∑ v : Keys key domain, f v.val := by
      unfold PESS.HashMoments.bin
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : hash v.val = t <;> simp [hv, f, profile]
    _ = ∑ v ∈ domain.image key, f v := Finset.sum_coe_sort _ _
    _ = _ := by
      rw [binDomain_card]
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : hash v = t <;> simp [f, hv]

omit [Fintype T] in
theorem excess_bin_eq_excess (key : X → ℤ) (domain : Finset X) (hash : ℤ → T) (t : T) :
    PESS.HashMoments.bin (fun v : Keys key domain => hash v.val)
      (fun v => ((profile key domain v - 1 : ℕ) : ℝ)) t =
      ((binDomain key domain hash t).card - ((binDomain key domain hash t).image key).card : ℕ) := by
  classical
  let f : ℤ → ℝ := fun v => if hash v = t then ((count key domain v - 1 : ℕ) : ℝ) else 0
  calc
    _ = ∑ v : Keys key domain, f v.val := by
      unfold PESS.HashMoments.bin
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : hash v.val = t <;> simp [hv, f, profile]
    _ = ∑ v ∈ domain.image key, f v := Finset.sum_coe_sort _ _
    _ = _ := by
      rw [binDomain_excess]
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : hash v = t <;> simp [f, hv]

def primeHash (j : ℕ) (i : Fin (2 ^ j)) (v : ℤ) : Fin (PESS.PrimeHashList.primeRange j) :=
  PESS.PrimeHash.residueLabel (PESS.PrimeHashList.primeAt j i) (PESS.PrimeHashList.primeRange j)
    (PESS.PrimeHashList.primeList_spec j _ (PESS.PrimeHashList.primeAt_mem j i)).1.pos
    (PESS.PrimeHashList.primeList_spec j _ (PESS.PrimeHashList.primeAt_mem j i)).2 v

instance primeRange_neZero (j : ℕ) : NeZero (PESS.PrimeHashList.primeRange j) :=
  ⟨by unfold PESS.PrimeHashList.primeRange; positivity⟩

def primeLaw (j : ℕ) : Law (Fin (2 ^ j) × Fin (PESS.PrimeHashList.primeRange j)) :=
  PESS.HashMoments.withUniformLabel (PESS.PrimeHash.uniformLaw (Fin (2 ^ j)))

/-- The actual generated prime index and padded label produce a good actual input bin. -/
theorem prime_good_actual (key : X → ℤ) (domain : Finset X) (j L : ℕ) (S Δ : ℝ)
    (hM : 0 < domain.card) (hΔ : 0 < Δ) (hS : 0 < S)
    (hF : Δ ≤ (domain.card - (domain.image key).card : ℕ))
    (hsize : S * L ≤ (2 ^ j : ℕ))
    (hbound : ∀ u v : Keys key domain, u ≠ v → (v.val - u.val).natAbs < 2 ^ L)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile key domain) : ℝ) < Δ ^ 2 / S) :
    S / (8 * PESS.PrimeHashList.primeRange j) ≤ (primeLaw j).mass (fun z =>
      ((binDomain key domain (primeHash j z.1) z.2).card : ℝ) ≤ 32 * domain.card / S ∧
      Δ / (4 * PESS.PrimeHashList.primeRange j) ≤
        ((binDomain key domain (primeHash j z.1) z.2).card -
          ((binDomain key domain (primeHash j z.1) z.2).image key).card : ℕ)) := by
  have hpop : (∑ v, (profile key domain v : ℝ)) = domain.card := by
    exact_mod_cast population_eq_card key domain
  have hex : (∑ v, ((profile key domain v - 1 : ℕ) : ℝ)) =
      (domain.card - (domain.image key).card : ℕ) := by
    exact_mod_cast excess_eq_card_sub key domain
  have hpair : ∀ u v : Keys key domain, u ≠ v →
      (PESS.PrimeHash.uniformLaw (Fin (2 ^ j))).mass
        (fun i => primeHash j i u.val = primeHash j i v.val) ≤ 1 / S := by
    intro u v huv
    simp only [primeHash, PESS.PrimeHash.residueLabel_eq_iff]
    apply PESS.PrimeHashList.indexed_prime_collision_bound j
      (fun h => huv (Subtype.ext h)) (hbound u v huv) hS hsize
  have hdiag := PESS.PrimeHash.profile_diagonal_of_few_pairs (profile key domain)
    hS hΔ.le (by rwa [excess_eq_card_sub]) hfew
  have hg := PESS.HashMoments.good_bin_mass_of_hashing
    (PESS.PrimeHash.uniformLaw (Fin (2 ^ j)))
    (fun i (v : Keys key domain) => primeHash j i v.val)
    (fun v => (profile key domain v : ℝ))
    (fun v => ((profile key domain v - 1 : ℕ) : ℝ)) S Δ
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by rw [hpop]; exact_mod_cast hM) (by rw [hex]; exact hΔ.trans_le hF) hS hΔ.le
    (by rwa [hex]) hpair hdiag
  simpa only [Fintype.card_fin, count_bin_eq_card, excess_bin_eq_excess, hpop, primeLaw] using hg

end

end PESS.DenseAlgorithmFibers
