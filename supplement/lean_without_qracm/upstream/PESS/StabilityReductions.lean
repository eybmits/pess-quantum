module

public import PESS.CoreFamilyUniform

@[expose] public section

open scoped BigOperators

namespace PESS.StabilityReductions

open PESS.CarryCore PESS.MixedRadix PESS.KernelStructure PESS.KernelDomain
open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering

variable {m : ℕ}

/-- Decode an ordered digit vector back into the original coordinate order. -/
def undoOrder (d : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    DigitBox (fun h => d (p h)) ≃ DigitBox d where
  toFun x := ⟨fun h => x.val (p.symm h), fun h => by simpa using x.property (p.symm h)⟩
  invFun x := ⟨fun h => x.val (p h), fun h => x.property (p h)⟩
  left_inv x := by apply Subtype.ext; funext h; simp
  right_inv x := by apply Subtype.ext; funext h; simp

theorem undoOrder_sum (d : Fin m → ℕ) (a : Fin m → ℤ) (p : Equiv.Perm (Fin m))
    (x : DigitBox (fun h => d (p h))) :
    weightedSum a ((undoOrder d p) x).val = weightedSum (fun h => a (p h)) x.val := by
  unfold weightedSum
  change (∑ h, a h * (x.val (p.symm h) : ℤ)) = _
  have he := Equiv.sum_comp p (fun h => a h * (x.val (p.symm h) : ℤ))
  simpa only [Equiv.symm_apply_apply] using he.symm

theorem totalExcess_order (d a : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    totalExcess (fun x : DigitBox (fun h => d (p h)) =>
      weightedSum (fun h => (a (p h) : ℤ)) x.val) =
    totalExcess (fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val) := by
  have h := excess_image_of_commuting
    (f := fun x : DigitBox (fun h => d (p h)) => weightedSum (fun h => (a (p h) : ℤ)) x.val)
    (g := fun x : DigitBox d => weightedSum (fun h => (a h : ℤ)) x.val)
    (φ := undoOrder d p) (τ := id) Finset.univ
    (undoOrder d p).injective Function.injective_id (undoOrder_sum d (fun h => (a h : ℤ)) p)
  rw [Finset.image_univ_of_surjective (undoOrder d p).surjective] at h
  exact h.symm

abbrev orderedD (d a : Fin m → ℕ) := fun h => d (ordering d a h)
abbrev orderedA (d a : Fin m → ℕ) := fun h => a (ordering d a h)

theorem ordered_certificate (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    1 ≤ A (orderedD d a) (orderedA d a) ∧
    A (orderedD d a) (orderedA d a) < 34 *
      (totalExcess (fun x : DigitBox (orderedD d a) => weightedSum (fun h => (orderedA d a h : ℤ)) x.val) : ℤ) := by
  have hc := ordering_pigeonhole_certificate d a hd ha hpess
  rw [totalExcess_order, PESS.CoreFamilyConstruction.totalExcess_eq_boxExcess]
  exact hc

def familyPlan (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :=
  PESS.CoreFamilyUniform.construct (orderedD d a) (orderedA d a)
    (fun h => hd (ordering d a h)) (ordered_certificate d a hd ha hpess).1

def familyLift (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ PESS.CoreFamilyUniform.tags (familyPlan d a hd ha hpess).val) :
    PESS.CoreFamilyUniform.Input (familyPlan d a hd ha hpess).val tag → DigitBox d :=
  fun u => undoOrder d (ordering d a)
    (PESS.CoreFamilyUniform.lift (orderedD d a) (fun h => hd (ordering d a h))
      (familyPlan d a hd ha hpess).val tag ht u)

/-- Full structural reduction from the original promised positive-integer
input, including the executed ordering and decoding back to the original
coordinates. No structural certificate is supplied by the caller. -/
theorem integer_family_correct (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    let p := (familyPlan d a hd ha hpess).val
    (PESS.CoreFamilyUniform.tags p).card ≤ m + 1 ∧
    (∀ tag : PESS.CoreFamilyUniform.Tag p,
      (Fintype.card (PESS.CoreFamilyUniform.Input p tag) : ℤ) <
        64 * A (orderedD d a) (orderedA d a)) ∧
    (∀ tag : PESS.CoreFamilyUniform.Tag p, ∀ ht : tag ∈ PESS.CoreFamilyUniform.tags p,
      ∀ u v : PESS.CoreFamilyUniform.Input p tag,
      u ≠ v →
      PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a) p tag u =
        PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a) p tag v →
      familyLift d a hd ha hpess tag ht u ≠ familyLift d a hd ha hpess tag ht v ∧
      weightedSum (fun h => (a h : ℤ)) (familyLift d a hd ha hpess tag ht u).val =
        weightedSum (fun h => (a h : ℤ)) (familyLift d a hd ha hpess tag ht v).val) ∧
    ∃ tag ∈ PESS.CoreFamilyUniform.tags p,
      (A (orderedD d a) (orderedA d a)) ^ 2 < 34 ^ 2 * (boxPopulation d : ℤ) *
        (totalExcess (PESS.CoreFamilyUniform.key (orderedD d a) (orderedA d a) p tag) : ℤ) := by
  dsimp only
  have hcert := ordered_certificate d a hd ha hpess
  have hspec := PESS.CoreFamilyUniform.construct_specification (orderedD d a) (orderedA d a)
    (fun h => hd (ordering d a h)) hcert.1 hcert.2
  dsimp only at hspec
  refine ⟨hspec.1, hspec.2.1, ?_, ?_⟩
  · intro tag ht u v hne heq
    obtain ⟨hne', heq'⟩ := hspec.2.2.1 tag ht u v hne heq
    constructor
    · intro hbad
      exact hne' ((undoOrder d (ordering d a)).injective hbad)
    · unfold familyLift
      rw [undoOrder_sum, undoOrder_sum]
      exact heq'
  · obtain ⟨tag, ht, hg⟩ := hspec.2.2.2
    refine ⟨tag, ht, ?_⟩
    simpa only [familyPlan, population_permutation] using hg

def kernel (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :=
  PESS.KernelConstruction.construct (orderedD d a) (orderedA d a)
    (fun h => hd (ordering d a h)) (fun h => ha (ordering d a h))
    (by simpa only [span_permutation, population_permutation] using hpess)

/-- The executed stability ordering followed by the executed small-kernel
constructor has the promised small population and original-input lifts. -/
theorem integer_kernel_correct (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    let k := (kernel d a hd ha hpess).val
    0 < k.modulus ∧ k.modulus <
      (Fintype.card (PESS.KernelConstruction.Input (orderedD d a) k.shape) : ℤ) ∧
    (Fintype.card (PESS.KernelConstruction.Input (orderedD d a) k.shape) : ℤ) <
      16 * A (orderedD d a) (orderedA d a) ∧
    ∀ x y : PESS.KernelConstruction.Input (orderedD d a) k.shape, x ≠ y →
      PESS.KernelConstruction.key (orderedD d a) (orderedA d a) k.shape x % k.modulus =
        PESS.KernelConstruction.key (orderedD d a) (orderedA d a) k.shape y % k.modulus →
      let u := undoOrder d (ordering d a) (k.recover x y).1
      let v := undoOrder d (ordering d a) (k.recover x y).2
      u ≠ v ∧ weightedSum (fun h => (a h : ℤ)) u.val =
        weightedSum (fun h => (a h : ℤ)) v.val := by
  dsimp only
  have hv := (kernel d a hd ha hpess).property
  have hcard := PESS.KernelConstruction.population_eq_card (orderedD d a) (kernel d a hd ha hpess).val.shape
  refine ⟨hv.1, ?_, ?_, ?_⟩
  · rw [← hcard]; exact hv.2.1
  · rw [← hcard]; exact hv.2.2.1
  · intro x y hne hmod
    obtain ⟨hn, hs⟩ := hv.2.2.2 x y hne hmod
    constructor
    · intro hbad
      exact hn ((undoOrder d (ordering d a)).injective hbad)
    · rw [undoOrder_sum, undoOrder_sum]
      exact hs

end PESS.StabilityReductions
