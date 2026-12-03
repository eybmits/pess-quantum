module

public import PESS.CoreProductEncoding
public import PESS.CountingWeighted

@[expose] public section

open scoped BigOperators

namespace PESS.CoreCountingTransport

open PESS.CarryCore PESS.CoreProductEncoding PESS.CountingBox PESS.CountingWeighted

variable {m : ℕ}

def input (d : Fin m → ℕ) (a : Fin m → ℤ) : PESS.CountingWeighted.Input :=
  List.ofFn (fun h => (a h, d h - 1))

theorem inputBounds_eq (d : Fin m → ℕ) (a : Fin m → ℤ) :
    inputBounds (input d a) = List.ofFn (fun h => d h - 1) := by
  simp [inputBounds, input, List.map_ofFn, Function.comp_def]

def values {d : Fin m → ℕ} (x : DigitBox d) : List ℕ := List.ofFn x.val

theorem values_valid (d : Fin m → ℕ) (a : Fin m → ℤ) (x : DigitBox d) :
    List.Forall₂ (fun b v => v ≤ b) (inputBounds (input d a)) (values x) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [inputBounds_eq, values]
  · intro j hj hv
    have hjm : j < m := by simpa only [inputBounds_eq, List.length_ofFn] using hj
    have hx := x.property ⟨j, hjm⟩
    simpa [inputBounds_eq, values, List.get_ofFn] using
      (show x.val ⟨j, hjm⟩ ≤ d ⟨j, hjm⟩ - 1 by omega)

def toWeighted (d : Fin m → ℕ) (a : Fin m → ℤ) (x : DigitBox d) : InputBox (input d a) :=
  fromValid (inputBounds (input d a)) (values x) (values_valid d a x)

theorem toWeighted_toList (d : Fin m → ℕ) (a : Fin m → ℤ) (x : DigitBox d) :
    toList (toWeighted d a x) = values x := toList_fromValid _ _ _

def fromWeighted (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (x : InputBox (input d a)) : DigitBox d := by
  refine ⟨fun h => (x ⟨h.val, by simpa only [inputBounds, input, List.length_map, List.length_ofFn] using h.isLt⟩).val, ?_⟩
  intro h
  have hx := (x ⟨h.val, by simpa only [inputBounds, input, List.length_map, List.length_ofFn] using h.isLt⟩).isLt
  have hdh := hd h
  simp [inputBounds_eq] at hx
  change (x ⟨h.val, by simpa only [inputBounds, input, List.length_map, List.length_ofFn] using h.isLt⟩).val < d h
  omega

theorem fromWeighted_values (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (x : InputBox (input d a)) : values (fromWeighted d a hd x) = toList x := by
  apply List.ext_getElem
  · simp [values, toList, inputBounds, input]
  · intro j hj hx
    simp [values, toList, fromWeighted]

def boxEquiv (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h) :
    DigitBox d ≃ InputBox (input d a) where
  toFun := toWeighted d a
  invFun := fromWeighted d a hd
  left_inv x := by
    apply Subtype.ext
    funext h
    simp [fromWeighted, toWeighted, fromValid, values]
  right_inv x := by
    apply toList_injective
    rw [toWeighted_toList, fromWeighted_values]

theorem key_encode (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h) (x : DigitBox d) :
    PESS.CountingWeighted.key (input d a) (boxEquiv d a hd x) = weightedSum a x.val := by
  change integerWeightedKey (input d a) (toList (toWeighted d a x)) = _
  rw [toWeighted_toList]
  have he : List.zipWith (fun (w : ℤ × ℕ) (z : ℕ) => (z : ℤ) * w.1) (input d a) (values x) =
      List.ofFn (fun h => (x.val h : ℤ) * a h) := by
    apply List.ext_getElem
    · simp [input, values]
    · intro j hj hh
      simp [input, values]
  change (List.zipWith (fun (w : ℤ × ℕ) (z : ℤ) => z * w.1) (input d a)
    ((values x).flatMap (fun (z : ℕ) => [(z : ℤ)]))).sum = _
  rw [← List.map_eq_flatMap, List.zipWith_map_right, he, List.sum_ofFn]
  simp only [weightedSum, mul_comm]

variable {X : Type*} {f : X → ℤ}

def descriptionInput (D : Description X f) : PESS.CountingWeighted.Input := input D.radix D.weight

def descriptionEquiv (D : Description X f) : X ≃ InputBox (descriptionInput D) :=
  D.encode.trans (boxEquiv D.radix D.weight D.positive)

theorem description_key (D : Description X f) (x : X) :
    PESS.CountingWeighted.key (descriptionInput D) (descriptionEquiv D x) = f x := by
  change PESS.CountingWeighted.key (input D.radix D.weight)
    (boxEquiv D.radix D.weight D.positive (D.encode x)) = f x
  rw [key_encode, D.key_eq]

theorem description_card (D : Description X f) [Fintype X] :
    Fintype.card (InputBox (descriptionInput D)) = Fintype.card X :=
  (Fintype.card_congr (descriptionEquiv D)).symm

theorem description_excess (D : Description X f) [Fintype X] [DecidableEq X] :
    totalExcess (PESS.CountingWeighted.key (descriptionInput D)) = totalExcess f := by
  have h := excess_image_of_commuting (f := f)
    (g := PESS.CountingWeighted.key (descriptionInput D))
    (φ := descriptionEquiv D) (τ := id) Finset.univ
    (descriptionEquiv D).injective Function.injective_id (description_key D)
  rw [Finset.image_univ_of_surjective (descriptionEquiv D).surjective] at h
  exact h

end PESS.CoreCountingTransport
