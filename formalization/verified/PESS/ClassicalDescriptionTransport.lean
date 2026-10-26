module

public import PESS.ClassicalRecovery
public import PESS.CountingOrdinaryBridge

@[expose] public section

/-!
# Counted coordinate transports for concrete product descriptions

These adapters materialize the coordinate arrays used by the full, low,
and carry descriptions.  The weighted/bit-additive bound transports are
type casts followed by counted coordinate copies, not arbitrary maps.
-/

namespace PESS.ClassicalDescriptionTransport

open ClassicalCoordinates ClassicalRecovery CarryCore KernelDomain CoreProductEncoding
open CoreFamilyUniform

set_option maxHeartbeats 1600000

variable {m : ℕ}

def digitCopy {d : Fin m → ℕ} (x : DigitBox d) : Run (DigitBox d) :=
  let copied := collect (fun j => (⟨x.val j, [.read, .write]⟩ : Run ℕ))
  ⟨⟨copied.value, x.property⟩, copied.trace⟩

theorem digitCopy_value {d : Fin m → ℕ} (x : DigitBox d) : (digitCopy x).value = x := rfl

theorem digitCopy_cost {d : Fin m → ℕ} (x : DigitBox d) : (digitCopy x).cost = 2 * m := by
  have hc := collect_cost (fun j : Fin m => (⟨x.val j, [.read, .write]⟩ : Run ℕ))
  simpa [digitCopy, Run.cost, Nat.mul_comm] using hc

def lowDecode (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (x : DigitBox (lowRadix d i t)) : Run (LowDigits d i t) :=
  let copied := collect (fun j => (⟨x.val j, [.read, .write]⟩ : Run ℕ))
  ⟨⟨copied.value, ((lowBoxEquiv d i t).symm x).property⟩, copied.trace⟩

theorem lowDecode_value (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (x : DigitBox (lowRadix d i t)) :
    (lowDecode d i t x).value = (lowBoxEquiv d i t).symm x := rfl

theorem lowDecode_cost (d : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (x : DigitBox (lowRadix d i t)) : (lowDecode d i t x).cost = 2 * m := by
  have hc := collect_cost (fun j : Fin m => (⟨x.val j, [.read, .write]⟩ : Run ℕ))
  simpa [lowDecode, Run.cost, Nat.mul_comm] using hc

def carryDecode (d : Fin m → ℕ) (i : Fin m) (s : ℕ)
    (x : DigitBox (Fin.snoc (lowRadix d i s) 2)) : Run (LowDigits d i s × Bool) :=
  let lower : DigitBox (lowRadix d i s) := ((appendBox (lowRadix d i s) 2).symm x).1
  let decoded := lowDecode d i s lower
  let last : Fin 2 := ((appendBox (lowRadix d i s) 2).symm x).2
  ⟨(decoded.value, finTwoEquiv last), decoded.trace ++ [.read, .compare, .write]⟩

theorem carryDecode_value (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀j, 1 ≤ d j)
    (i j : Fin m) (s : ℕ) (hs : 1 ≤ s)
    (x : DigitBox (carryDescription d a hd i j s hs).radix) :
    (carryDecode d i s x).value = (carryDescription d a hd i j s hs).encode.symm x := rfl

theorem carryDecode_cost (d : Fin m → ℕ) (i : Fin m) (s : ℕ)
    (x : DigitBox (Fin.snoc (lowRadix d i s) 2)) :
    (carryDecode d i s x).cost = 2 * m + 3 := by
  have hl := lowDecode_cost d i s (((appendBox (lowRadix d i s) 2).symm x).1)
  simp only [carryDecode, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def familyDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : DigitBox (familyDescription d a hd p tag).radix) : Run (Input p tag) := by
  cases p with
  | full => exact digitCopy x
  | split i b =>
    cases tag with
    | internal => exact lowDecode d i (b.t + b.s) x
    | carry j => exact carryDecode d i b.s x

theorem familyDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : DigitBox (familyDescription d a hd p tag).radix) :
    (familyDecode d a hd p tag x).value = (familyDescription d a hd p tag).encode.symm x := by
  cases p with
  | full => rfl
  | split i b => cases tag <;> rfl

theorem familyDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : DigitBox (familyDescription d a hd p tag).radix) :
    (familyDecode d a hd p tag x).cost ≤ 2 * m + 3 := by
  cases p with
  | full => exact (digitCopy_cost (m := m) (d := d) x).le.trans (by omega)
  | split i b =>
    cases tag with
    | internal => exact (lowDecode_cost d i (b.t + b.s) x).le.trans (by omega)
    | carry j => exact (carryDecode_cost d i b.s x).le

theorem family_dimension (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p) :
    (familyDescription d a hd p tag).dimension ≤ m + 1 := by
  cases p with
  | full => change m ≤ m + 1; omega
  | split i b =>
    cases tag with
    | internal => change m ≤ m + 1; omega
    | carry j => exact le_rfl

def fromWeightedRun (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀j, 1 ≤ d j)
    (x : CountingWeighted.InputBox (CoreCountingTransport.input d a)) : Run (DigitBox d) :=
  digitCopy (CoreCountingTransport.fromWeighted d a hd x)

theorem fromWeightedRun_value (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀j, 1 ≤ d j)
    (x : CountingWeighted.InputBox (CoreCountingTransport.input d a)) :
    (fromWeightedRun d a hd x).value = (CoreCountingTransport.boxEquiv d a hd).symm x := rfl

theorem fromWeightedRun_cost (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀j, 1 ≤ d j)
    (x : CountingWeighted.InputBox (CoreCountingTransport.input d a)) :
    (fromWeightedRun d a hd x).cost = 2 * m := digitCopy_cost _

def familyCountingDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingWeighted.InputBox (CoreCountingTransport.descriptionInput (familyDescription d a hd p tag))) :
    Run (Input p tag) :=
  let D := familyDescription d a hd p tag
  let coords := fromWeightedRun D.radix D.weight D.positive x
  let result := familyDecode d a hd p tag coords.value
  ⟨result.value, coords.trace ++ result.trace⟩

theorem familyCountingDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingWeighted.InputBox (CoreCountingTransport.descriptionInput (familyDescription d a hd p tag))) :
    (familyCountingDecode d a hd p tag x).value =
      (CoreCountingTransport.descriptionEquiv (familyDescription d a hd p tag)).symm x := by
  simp only [familyCountingDecode, familyDecode_value, fromWeightedRun_value]
  rfl

theorem familyCountingDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingWeighted.InputBox (CoreCountingTransport.descriptionInput (familyDescription d a hd p tag))) :
    (familyCountingDecode d a hd p tag x).cost ≤ 4 * m + 5 := by
  let D := familyDescription d a hd p tag
  have hf := fromWeightedRun_cost D.radix D.weight D.positive x
  have hd' := familyDecode_cost d a hd p tag (fromWeightedRun D.radix D.weight D.positive x).value
  have hm := family_dimension d a hd p tag
  change D.dimension ≤ m + 1 at hm
  simp only [familyCountingDecode, Run.cost, List.length_append] at *
  change _ + _ ≤ _
  dsimp only [D] at hf hd' hm
  omega

def copyBox (bounds : List ℕ) (x : CountingBox.Box bounds) : Run (CountingBox.Box bounds) :=
  ⟨fun j => x j, (List.ofFn (fun _ : Fin bounds.length => [Operation.read, Operation.write])).flatten⟩

theorem copyBox_value (bounds : List ℕ) (x : CountingBox.Box bounds) : (copyBox bounds x).value = x := rfl

theorem copyBox_cost (bounds : List ℕ) (x : CountingBox.Box bounds) :
    (copyBox bounds x).cost = 2 * bounds.length := by
  simp [copyBox, Run.cost, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  omega

def ordinaryToWeighted (input : CountingWeighted.Input)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.program input)) :
    Run (CountingWeighted.InputBox input) :=
  copyBox _ ((CountingOrdinaryBridge.equivalence input).symm x)

theorem ordinaryToWeighted_value (input : CountingWeighted.Input)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.program input)) :
    (ordinaryToWeighted input x).value = (CountingOrdinaryBridge.equivalence input).symm x := rfl

theorem ordinaryToWeighted_cost (input : CountingWeighted.Input)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.program input)) :
    (ordinaryToWeighted input x).cost = 2 * input.length := by
  rw [ordinaryToWeighted, copyBox_cost]
  simp only [CountingWeighted.inputBounds, List.length_map]

def familyOrdinaryDecode (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag))) :
    Run (Input p tag) :=
  let weighted := ordinaryToWeighted (CoreCountingTransport.descriptionInput (familyDescription d a hd p tag)) x
  let result := familyCountingDecode d a hd p tag weighted.value
  ⟨result.value, weighted.trace ++ result.trace⟩

theorem familyOrdinaryDecode_value (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag))) :
    (familyOrdinaryDecode d a hd p tag x).value =
      (CountingOrdinaryBridge.descriptionEquiv (familyDescription d a hd p tag)).symm x := by
  simp only [familyOrdinaryDecode, familyCountingDecode_value, ordinaryToWeighted_value]
  rfl

theorem familyOrdinaryDecode_cost (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)
    (x : CountingBitAdditive.InputBox (CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag))) :
    (familyOrdinaryDecode d a hd p tag x).cost ≤ 6 * m + 7 := by
  let D := familyDescription d a hd p tag
  have hw := ordinaryToWeighted_cost (CoreCountingTransport.descriptionInput D) x
  have hr := familyCountingDecode_cost d a hd p tag
    (ordinaryToWeighted (CoreCountingTransport.descriptionInput D) x).value
  have hm := family_dimension d a hd p tag
  have hlen : (CoreCountingTransport.descriptionInput D).length = D.dimension := by
    simp only [CoreCountingTransport.descriptionInput, CoreCountingTransport.input, List.length_ofFn]
  rw [hlen] at hw
  simp only [familyOrdinaryDecode, Run.cost, List.length_append] at *
  dsimp only [D] at hw hr
  omega

end PESS.ClassicalDescriptionTransport
