module

public import PESS.CompactBoxSplit
public import PESS.DirectClassicalCost

@[expose] public section

/-! Executed compact left enumeration and coordinate-copy collision recovery. -/

namespace PESS.CompactEnumerationCost

open scoped BigOperators
open CarryCore CompactBoxSplit KernelDomain KernelStructure

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

variable {m : ℕ}

def coordinate (d : Fin m → ℕ) (i : Fin m) (h r : ℕ) (j : Fin m) : ℕ :=
  if j < i then (r / h) / place d j % d j else if j = i then r % h else 0

theorem coordinate_eq (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (r : Fin (place d i * h)) (j : Fin m) :
    coordinate d i h r.val j = ((lowRankEquiv d i h).symm r).val j := by
  change coordinate d i h r.val j = lowCoordinates d i h _ j
  by_cases hlo : j < i
  · simp only [coordinate, lowCoordinates, hlo, ↓reduceDIte, ↓reduceIte]
    change (r.val / h) / place d j % d j =
      ((finPiFinEquiv (n := fun a : Fin i.val => d (Fin.castLE i.isLt.le a))).symm
        ⟨r.val / h, _⟩ ⟨j.val, hlo⟩).val
    change (r.val / h) / place d j % d j =
      (r.val / h) / (∏ a : Fin j.val, d (Fin.castLE j.isLt.le a)) % d j
    rw [MixedRadix.prefix_product]
    rfl
  · by_cases he : j = i
    · subst j
      simp only [coordinate, lowCoordinates, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp only [coordinate, lowCoordinates, hlo, he, ↓reduceDIte, ↓reduceIte]

/-- Product places are computed by the literal instrumented fold; this
version does not assume that precomputed places have already been cached. -/
def coordinateWithCost (d : Fin m → ℕ) (i : Fin m) (h r : ℕ) (j : Fin m) : ℕ × ℕ :=
  if j < i then
    let p := DirectClassicalCost.productWithCost (List.ofFn (fun a : Fin j.val => d (Fin.castLE j.isLt.le a)))
    ((r / h) / p.1 % d j, p.2 + j.val + 6)
  else if j = i then (r % h, 4) else (0, 3)

theorem coordinate_output (d : Fin m → ℕ) (i : Fin m) (h r : ℕ) (j : Fin m) :
    (coordinateWithCost d i h r j).1 = coordinate d i h r j := by
  unfold coordinateWithCost coordinate
  split_ifs
  · simp only [DirectClassicalCost.product_output, List.prod_ofFn, MixedRadix.prefix_product]
    rfl
  · rfl
  · rfl

theorem coordinate_work (d : Fin m → ℕ) (i : Fin m) (h r : ℕ) (j : Fin m) :
    (coordinateWithCost d i h r j).2 ≤ 3 * m + 7 := by
  unfold coordinateWithCost
  split_ifs
  · simp only [DirectClassicalCost.product_work, List.length_ofFn]
    have := j.isLt
    omega
  · omega
  · omega

def decodeWithCost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (r : Fin (place d i * h)) :
    LowDigits d i h × ℕ :=
  let entries := Vector.ofFn (fun j => coordinateWithCost d i h r.val j)
  let values : Fin m → ℕ := fun j => entries[j].1
  have he : values = ((lowRankEquiv d i h).symm r).val := by
    funext j
    simp only [values, entries, Fin.getElem_fin, Vector.getElem_ofFn, coordinate_output, coordinate_eq]
  (⟨values, he ▸ ((lowRankEquiv d i h).symm r).property⟩,
    (∑ j : Fin m, entries[j].2) + m + 1)

theorem decode_output (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (r : Fin (place d i * h)) :
    (decodeWithCost d i h r).1 = (lowRankEquiv d i h).symm r := by
  apply Subtype.ext
  funext j
  simp only [decodeWithCost, Fin.getElem_fin, Vector.getElem_ofFn, coordinate_output, coordinate_eq]

theorem decode_work (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (r : Fin (place d i * h)) :
    (decodeWithCost d i h r).2 ≤ 8 * (m + 1) ^ 2 := by
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => coordinate_work d i h r.val j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [decodeWithCost, Fin.getElem_fin, Vector.getElem_ofFn]
  nlinarith

def enumerateWithCost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) : List (LowDigits d i h) × ℕ :=
  let entries := List.ofFn (fun r : Fin (place d i * h) => decodeWithCost d i h r)
  (entries.map Prod.fst, (entries.map Prod.snd).sum + place d i * h)

theorem enumerate_output (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    (enumerateWithCost d i h).1 = leftInputs d i h := by
  simp only [enumerateWithCost, List.map_ofFn, Function.comp_def, decode_output, leftInputs]

theorem enumerate_work (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    (enumerateWithCost d i h).2 ≤ 9 * (m + 1) ^ 2 * (leftInputs d i h).length := by
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin (place d i * h)))) => decode_work d i h r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [enumerateWithCost, List.map_ofFn, List.sum_ofFn, Function.comp_def, leftInputs_length]
  have hp : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm := Nat.mul_le_mul_right (place d i * h) hp
  nlinarith

theorem enumerate_cost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    (enumerateWithCost d i h).2 ≤ 10 * (m + 1) ^ 2 * (place d i * h) := by
  have hw := enumerate_work d i h
  rw [leftInputs_length] at hw
  nlinarith

def includeWithCost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i)
    (x : LowDigits d i h) : DigitBox d × ℕ :=
  let copied := Vector.ofFn x.val
  (⟨fun j : Fin m => copied[j], by
    intro j
    have hp := (includeLow d i h hd hh x).property j
    change x.val j < d j at hp
    simpa only [copied, Fin.getElem_fin, Vector.getElem_ofFn] using hp⟩, m + 1)

theorem include_output (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i)
    (x : LowDigits d i h) : (includeWithCost d i h hd hh x).1 = includeLow d i h hd hh x := by
  apply Subtype.ext
  funext j
  simp [includeWithCost, includeLow]

def collisionWithCost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i) :
    Option (LowDigits d i h × LowDigits d i h) → Option (DigitBox d × DigitBox d) × ℕ
  | none => (none, 1)
  | some (x, y) =>
      let u := includeWithCost d i h hd hh x
      let v := includeWithCost d i h hd hh y
      (some (u.1, v.1), u.2 + v.2 + 1)

theorem collision_output (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i)
    (o : Option (LowDigits d i h × LowDigits d i h)) :
    (collisionWithCost d i h hd hh o).1 =
      o.map (fun xy => (includeLow d i h hd hh xy.1, includeLow d i h hd hh xy.2)) := by
  cases o <;> simp only [collisionWithCost, include_output, Option.map_none, Option.map_some]

theorem collision_work (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i)
    (o : Option (LowDigits d i h × LowDigits d i h)) :
    (collisionWithCost d i h hd hh o).2 ≤ 2 * m + 3 := by
  cases o <;> simp [collisionWithCost, includeWithCost] <;> omega

theorem collision_cost (d : Fin m → ℕ) (i : Fin m) (h : ℕ) (hd : ∀j, 1 ≤ d j) (hh : h ≤ d i)
    (o : Option (LowDigits d i h × LowDigits d i h)) :
    (collisionWithCost d i h hd hh o).2 ≤ 10 * (m + 1) := by
  have hw := collision_work d i h hd hh o
  omega

end PESS.CompactEnumerationCost
