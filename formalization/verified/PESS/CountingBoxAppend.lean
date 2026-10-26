module
public import PESS.CountingBox

@[expose] public section

/-! # A literal auxiliary digit appended to a numerical box -/

namespace PESS.CountingBoxAppend

open PESS.CountingBox

variable (bounds : List ℕ) (b : ℕ)

def append (x : Box bounds) (h : Fin (b + 1)) : Box (bounds ++ [b]) :=
  fromValid (bounds ++ [b]) (toList x ++ [h.val])
    (List.rel_append (toList_valid x) (List.Forall₂.cons (Nat.le_of_lt_succ h.isLt) List.Forall₂.nil))

theorem append_toList (x : Box bounds) (h : Fin (b + 1)) :
    toList (append bounds b x h) = toList x ++ [h.val] := toList_fromValid _ _ _

def front (y : Box (bounds ++ [b])) : Box bounds :=
  fromValid bounds ((toList y).take bounds.length) (by
    have h := List.forall₂_take bounds.length (toList_valid y)
    simpa using h)

def last (y : Box (bounds ++ [b])) : Fin (b + 1) :=
  ⟨(y ⟨bounds.length, by simp⟩).val, by
    have h := (y ⟨bounds.length, by simp⟩).isLt
    simpa using h⟩

theorem front_toList (y : Box (bounds ++ [b])) :
    toList (front bounds b y) = (toList y).take bounds.length := toList_fromValid _ _ _

theorem last_val (y : Box (bounds ++ [b])) :
    (last bounds b y).val = (toList y)[bounds.length]'(by simp [toList]) := by
  simp only [last, toList, List.getElem_ofFn]

theorem front_append (x : Box bounds) (h : Fin (b + 1)) :
    front bounds b (append bounds b x h) = x := by
  apply toList_injective bounds
  rw [front_toList, append_toList]
  have hl : (toList x).length = bounds.length := by simp [toList]
  rw [← hl, List.take_left]

theorem last_append (x : Box bounds) (h : Fin (b + 1)) :
    last bounds b (append bounds b x h) = h := by
  apply Fin.ext
  rw [last_val]
  simp only [append_toList]
  have hl : (toList x).length = bounds.length := by simp [toList]
  rw [List.getElem_append_right (by omega)]
  simp [hl]

theorem append_front_last (y : Box (bounds ++ [b])) :
    append bounds b (front bounds b y) (last bounds b y) = y := by
  apply toList_injective (bounds ++ [b])
  rw [append_toList, front_toList, last_val, List.take_append_getElem]
  have hl : (toList y).length = bounds.length + 1 := by simp [toList]
  rw [← hl, List.take_length]

/-- Both directions are explicit list/coordinate operations. -/
def equivalence : Box bounds × Fin (b + 1) ≃ Box (bounds ++ [b]) where
  toFun x := append bounds b x.1 x.2
  invFun y := (front bounds b y, last bounds b y)
  left_inv x := Prod.ext (front_append bounds b x.1 x.2) (last_append bounds b x.1 x.2)
  right_inv := append_front_last bounds b

end PESS.CountingBoxAppend
