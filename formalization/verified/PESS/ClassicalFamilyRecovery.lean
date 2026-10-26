module

public import PESS.ClassicalDescriptionTransport
public import PESS.ClassicalOrdering

@[expose] public section

/-!
# Executed core-family output maps

The concrete full/low/carry lift is followed by reads from the already
materialized inverse permutation.  The ordinary-program adapter composes
the counted description inverse with this lift to the original witness.
-/

namespace PESS.ClassicalFamilyRecovery

open ClassicalCoordinates ClassicalRecovery ClassicalDescriptionTransport
open CarryCore KernelDomain KernelLifting CoreProductEncoding CoreFamilyUniform
open StabilityReductions StabilityFourier StabilityProfile

set_option maxHeartbeats 1600000

variable {m : ℕ}

def typedCoordinates {d : Fin m → ℕ} (r : Run (Fin m → ℕ))
    (x : DigitBox d) (he : r.value = x.val) : Run (DigitBox d) :=
  ⟨⟨r.value, by rw [he]; exact x.property⟩, r.trace⟩

theorem typedCoordinates_value {d : Fin m → ℕ} (r : Run (Fin m → ℕ))
    (x : DigitBox d) (he : r.value = x.val) : (typedCoordinates r x he).value = x := Subtype.ext he

theorem typedCoordinates_cost {d : Fin m → ℕ} (r : Run (Fin m → ℕ))
    (x : DigitBox d) (he : r.value = x.val) : (typedCoordinates r x he).cost = r.cost := rfl

def liftRun (d : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (p : Plan d) (tag : Tag p)
    (ht : tag ∈ tags p) (x : Input p tag) : Run (DigitBox d) := by
  cases p with
  | full => exact digitCopy x
  | split i b =>
    cases tag with
    | internal =>
      exact digitCopy (CoreFamilyUniform.lift d hd (.split i b) .internal ht x)
    | carry j =>
      let result := carry d i j b.s x.1.val x.2
      let lifted := CoreFamilyUniform.lift d hd (.split i b) (.carry j) ht x
      refine typedCoordinates result lifted ?_
      exact carry_value d i j b.s x.1.val x.2

theorem liftRun_value (d : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (p : Plan d) (tag : Tag p)
    (ht : tag ∈ tags p) (x : Input p tag) :
    (liftRun d hd p tag ht x).value = CoreFamilyUniform.lift d hd p tag ht x := by
  cases p with
  | full => rfl
  | split i b =>
    cases tag with
    | internal => rfl
    | carry j =>
      apply Subtype.ext
      exact carry_value d i j b.s x.1.val x.2

theorem liftRun_cost (d : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (p : Plan d) (tag : Tag p)
    (ht : tag ∈ tags p) (x : Input p tag) :
    (liftRun d hd p tag ht x).cost ≤ 14 * m + 2 := by
  cases p with
  | full => exact (digitCopy_cost (m := m) (d := d) x).le.trans (by omega)
  | split i b =>
    cases tag with
    | internal =>
      exact (digitCopy_cost (m := m) (d := d) (CoreFamilyUniform.lift d hd (.split i b) .internal ht x)).le.trans (by omega)
    | carry j =>
      exact (carry_cost d i j b.s x.1.val x.2).trans (by omega)

def orderedLift (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : Input (familyPlan d a hd ha hpess).val tag) : Run (DigitBox d) :=
  let lifted := liftRun (orderedD d a) (fun j => hd (StabilityOrdering.ordering d a j))
    (familyPlan d a hd ha hpess).val tag ht x
  let copied := reorder perm.equiv lifted.value.val
  let out := familyLift d a hd ha hpess tag ht x
  let he : copied.value = out.val := by
    simp only [copied, lifted, reorder, collect, hp, liftRun_value, out, familyLift, undoOrder]
    rfl
  let result := typedCoordinates copied out he
  ⟨result.value, lifted.trace ++ result.trace⟩

theorem orderedLift_value (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : Input (familyPlan d a hd ha hpess).val tag) :
    (orderedLift d a hd ha hpess perm hp tag ht x).value = familyLift d a hd ha hpess tag ht x := by
  apply Subtype.ext
  simp only [orderedLift, typedCoordinates, reorder, collect, hp, liftRun_value,
    familyLift, undoOrder]
  rfl

theorem orderedLift_cost (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : Input (familyPlan d a hd ha hpess).val tag) :
    (orderedLift d a hd ha hpess perm hp tag ht x).cost ≤ 17 * m + 2 := by
  have hl := liftRun_cost (orderedD d a) (fun j => hd (StabilityOrdering.ordering d a j))
    (familyPlan d a hd ha hpess).val tag ht x
  have hr := reorder_cost perm.equiv
    (liftRun (orderedD d a) (fun j => hd (StabilityOrdering.ordering d a j))
      (familyPlan d a hd ha hpess).val tag ht x).value.val
  simp only [orderedLift, typedCoordinates, Run.cost, List.length_append] at *
  omega

def ordinaryRecover (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram
      (familyDescription (orderedD d a) (orderedA d a)
        (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
        (familyPlan d a hd ha hpess).val tag))) : Run (DigitBox d) :=
  let decoded := familyOrdinaryDecode (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag x
  let result := orderedLift d a hd ha hpess perm hp tag ht decoded.value
  ⟨result.value, decoded.trace ++ result.trace⟩

theorem ordinaryRecover_value (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram
      (familyDescription (orderedD d a) (orderedA d a)
        (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
        (familyPlan d a hd ha hpess).val tag))) :
    (ordinaryRecover d a hd ha hpess perm hp tag ht x).value =
      familyLift d a hd ha hpess tag ht
        ((CountingOrdinaryBridge.descriptionEquiv
          (familyDescription (orderedD d a) (orderedA d a)
            (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
            (familyPlan d a hd ha hpess).val tag)).symm x) := by
  simp only [ordinaryRecover, orderedLift_value, familyOrdinaryDecode_value]

theorem ordinaryRecover_cost (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
    (hpess : boxSpan d a + 1 < boxPopulation d)
    (perm : ClassicalOrdering.PermutationTable m)
    (hp : perm.equiv = StabilityOrdering.ordering d a)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram
      (familyDescription (orderedD d a) (orderedA d a)
        (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
        (familyPlan d a hd ha hpess).val tag))) :
    (ordinaryRecover d a hd ha hpess perm hp tag ht x).cost ≤ 23 * m + 9 := by
  let decoded := familyOrdinaryDecode (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag x
  have hd' := familyOrdinaryDecode_cost (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag x
  have hl := orderedLift_cost d a hd ha hpess perm hp tag ht decoded.value
  simp only [ordinaryRecover, Run.cost, List.length_append, decoded] at *
  omega

end PESS.ClassicalFamilyRecovery
