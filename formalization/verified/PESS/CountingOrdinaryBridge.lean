module

public import PESS.CountingCyclic
public import PESS.CoreCountingTransport
public import PESS.CountingBitSplit

@[expose] public section

open scoped BigOperators

namespace PESS.CountingOrdinaryBridge

open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CountingCyclic PESS.CountingWeighted

/-- A literal signed binary-place program for the ordinary weighted box. -/
def program (input : Input) : PESS.CountingBitAdditive.Program :=
  input.map (fun a => ordinaryIntDigit a.1 (encodeBits a.2.size a.2))

theorem program_bounds (input : Input) :
    PESS.CountingBitAdditive.programBounds (program input) = inputBounds input := by
  unfold PESS.CountingBitAdditive.programBounds program inputBounds
  simp only [List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, ordinaryIntDigit_bounds]
  exact encodeBits_value _ _ (Nat.lt_size_self _)

def equivalence (input : Input) : InputBox input ≃ PESS.CountingBitAdditive.InputBox (program input) :=
  CountingBox.congr (program_bounds input).symm

theorem equivalence_toList (input : Input) (x : InputBox input) :
    toList (equivalence input x) = toList x := CountingBox.congr_toList _ _

theorem place_key (a : ℤ) (bound x : ℕ) (hx : x ≤ bound) :
    PESS.CountingBitAdditive.placeKey (ordinaryIntDigit a (encodeBits bound.size bound))
      (encodeBits (ordinaryIntDigit a (encodeBits bound.size bound)).length x) = (x : ℤ) * a := by
  rw [ordinaryIntDigit_length, encodeBits_length,
    ordinaryIntDigit_key _ _ _ (by simp only [encodeBits_length]),
    encodeBits_value _ _ (hx.trans_lt (Nat.lt_size_self bound))]

theorem list_key (input : Input) (xs : List ℕ)
    (hv : List.Forall₂ (fun b x => x ≤ b) (inputBounds input) xs) :
    PESS.CountingBitAdditive.listKey (program input) xs = integerWeightedKey input xs := by
  induction input generalizing xs with
  | nil =>
      have he : xs = [] := by simpa only [inputBounds, List.map_nil, List.forall₂_nil_left_iff] using hv
      simp [he, program, PESS.CountingBitAdditive.listKey, integerWeightedKey]
  | cons a as ih =>
      cases xs with
      | nil => simp [program, PESS.CountingBitAdditive.listKey, integerWeightedKey]
      | cons x xs =>
          have hhead : x ≤ a.2 := (List.forall₂_cons.mp hv).1
          have htail := (List.forall₂_cons.mp hv).2
          simp only [program, List.map_cons, PESS.CountingBitAdditive.listKey,
            List.zipWith_cons_cons, List.sum_cons, integerWeightedKey]
          rw [place_key a.1 a.2 x hhead]
          exact congrArg ((x : ℤ) * a.1 + ·) (ih xs htail)

theorem key_encode (input : Input) (x : InputBox input) :
    PESS.CountingBitAdditive.key (program input) (equivalence input x) =
      PESS.CountingWeighted.key input x := by
  rw [PESS.CountingBitAdditive.key, equivalence_toList]
  exact list_key input (toList x) (toList_valid x)

theorem card_eq (input : Input) :
    Fintype.card (PESS.CountingBitAdditive.InputBox (program input)) = Fintype.card (InputBox input) :=
  (Fintype.card_congr (equivalence input)).symm

theorem excess_eq (input : Input) :
    PESS.CarryCore.totalExcess (PESS.CountingBitAdditive.key (program input)) =
      PESS.CarryCore.totalExcess (PESS.CountingWeighted.key input) :=
  totalExcess_equiv _ _ (equivalence input) id Function.injective_id (key_encode input)

variable {X : Type*} {f : X → ℤ}

def descriptionProgram (D : PESS.CoreProductEncoding.Description X f) :=
  program (PESS.CoreCountingTransport.descriptionInput D)

def descriptionEquiv (D : PESS.CoreProductEncoding.Description X f) :
    X ≃ PESS.CountingBitAdditive.InputBox (descriptionProgram D) :=
  (PESS.CoreCountingTransport.descriptionEquiv D).trans
    (equivalence (PESS.CoreCountingTransport.descriptionInput D))

theorem description_key (D : PESS.CoreProductEncoding.Description X f) (x : X) :
    PESS.CountingBitAdditive.key (descriptionProgram D) (descriptionEquiv D x) = f x := by
  change PESS.CountingBitAdditive.key (program (PESS.CoreCountingTransport.descriptionInput D))
    (equivalence _ (PESS.CoreCountingTransport.descriptionEquiv D x)) = _
  rw [key_encode, PESS.CoreCountingTransport.description_key]

theorem description_card (D : PESS.CoreProductEncoding.Description X f) [Fintype X] :
    Fintype.card (PESS.CountingBitAdditive.InputBox (descriptionProgram D)) = Fintype.card X :=
  (Fintype.card_congr (descriptionEquiv D)).symm

theorem description_excess (D : PESS.CoreProductEncoding.Description X f)
    [Fintype X] [DecidableEq X] :
    PESS.CarryCore.totalExcess (PESS.CountingBitAdditive.key (descriptionProgram D)) =
      PESS.CarryCore.totalExcess f :=
  totalExcess_equiv _ _ (descriptionEquiv D) id Function.injective_id (description_key D)

end PESS.CountingOrdinaryBridge
