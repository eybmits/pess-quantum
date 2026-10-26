module
public import PESS.CountingEncoding
public import PESS.DenseAlgorithmRanked
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Actual numerical box values decoded by the prepared table

The output type is a finite product of bounded natural digits. The decoder
extracts the numeric list returned by the already materialized suffix table
and packages it as this product; no enumeration, choice, or fresh compilation
occurs in a decoding call. The resulting `Ranked` record is the exact dense
algorithm access interface.
-/

namespace PESS.CountingBox

open scoped BigOperators
open PESS.CountingDigits PESS.CountingEncoding PESS.DenseAlgorithmRanked

abbrev Box (bounds : List ℕ) := (i : Fin bounds.length) → Fin (bounds[i] + 1)

def toList {bounds : List ℕ} (x : Box bounds) : List ℕ := List.ofFn (fun i => (x i).val)

def fromValid (bounds xs : List ℕ) (h : List.Forall₂ (fun b x => x ≤ b) bounds xs) : Box bounds :=
  fun i => ⟨xs[i.val]'(by rw [← h.length_eq]; exact i.isLt),
    Nat.lt_succ_iff.mpr (h.get i.isLt (by rw [← h.length_eq]; exact i.isLt))⟩

theorem toList_valid {bounds : List ℕ} (x : Box bounds) :
    List.Forall₂ (fun b x => x ≤ b) bounds (toList x) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [toList]
  · intro i hi hx
    simpa [toList, List.get_ofFn] using Nat.le_of_lt_succ (x ⟨i, hi⟩).isLt

theorem toList_fromValid (bounds xs : List ℕ) (h : List.Forall₂ (fun b x => x ≤ b) bounds xs) :
    toList (fromValid bounds xs h) = xs := by
  apply List.ext_getElem
  · simpa [toList] using h.length_eq
  · intro i hi hj
    simp [toList, fromValid]

theorem toList_injective (bounds : List ℕ) : Function.Injective (@toList bounds) := by
  intro x y hxy
  have hf := List.ofFn_injective hxy
  funext i
  exact Fin.ext (congrFun hf i)

theorem fromValid_toList {bounds : List ℕ} (x : Box bounds) :
    fromValid bounds (toList x) (toList_valid x) = x := by
  apply toList_injective bounds
  exact toList_fromValid _ _ _

/-- A bound-list equality transports digit values without changing any coordinate. -/
def congr {a b : List ℕ} (h : a = b) : Box a ≃ Box b := Equiv.cast (congrArg Box h)

theorem congr_toList {a b : List ℕ} (h : a = b) (x : Box a) : toList (congr h x) = toList x := by
  subst b
  rfl

variable {p : ℕ} [NeZero p]

def bounds (digits : List (List (Place p))) : List ℕ :=
  digits.map (fun d => value (d.map Prod.fst))

omit [NeZero p] in
theorem valid_iff (digits : List (List (Place p))) (xs : List ℕ) :
    Valid digits xs ↔ List.Forall₂ (fun b x => x ≤ b) (bounds digits) xs := by
  simp only [Valid, bounds, List.forall₂_map_left_iff]

theorem toList_digit_valid (digits : List (List (Place p))) (x : Box (bounds digits)) :
    Valid digits (toList x) := (valid_iff digits _).mpr (toList_valid x)

def fiber (digits : List (List (Place p))) (r : ZMod p) : Finset (Box (bounds digits)) :=
  Finset.univ.filter (fun x => numericKey digits (toList x) = r)

/-- A prepared table plus its proof-only specification; the table is an actual stored value. -/
structure Certified (digits : List (List (Place p))) (r : ZMod p) where
  table : PreparedBin p
  table_eq : table = prepareBin digits r

def prepareCertified (digits : List (List (Place p))) (r : ZMod p) : Certified digits r :=
  ⟨prepareBin digits r, rfl⟩

namespace Certified

variable {digits : List (List (Place p))} {r : ZMod p} (C : Certified digits r)

theorem decoder_eq (z : ℕ) : decodePrepared C.table z = unrankNumbers digits r z := by
  rw [C.table_eq, prepared_decode_eq]

theorem table_size : C.table.size =
    CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) := by
  rw [C.table_eq, prepared_size_eq]

theorem decoder_total (i : Fin C.table.size) : (decodePrepared C.table i.val).isSome := by
  have hz : i.val < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) := by
    exact lt_of_lt_of_eq i.isLt C.table_size
  obtain ⟨xs, hx, _, _⟩ := numeric_unrank_total digits r i.val hz
  apply Option.isSome_iff_exists.mpr
  refine ⟨xs, ?_⟩
  rw [C.decoder_eq]
  exact hx

/-- Every invocation reads the captured table in `C`; it never calls `prepareBin`. -/
def decodedList (i : Fin C.table.size) : List ℕ :=
  (decodePrepared C.table i.val).get (C.decoder_total i)

theorem decodedList_eq (i : Fin C.table.size) :
    decodePrepared C.table i.val = some (C.decodedList i) := Option.eq_some_of_isSome _

theorem decodedList_spec (i : Fin C.table.size) :
    Valid digits (C.decodedList i) ∧ numericKey digits (C.decodedList i) = r := by
  have hx : unrankNumbers digits r i.val = some (C.decodedList i) :=
    (C.decoder_eq i.val).symm.trans (C.decodedList_eq i)
  obtain ⟨_, _, hv, hk, _⟩ := unrankNumbers_witness digits r i.val (C.decodedList i) hx
  exact ⟨hv, hk⟩

def decodedBox (i : Fin C.table.size) : Box (bounds digits) :=
  fromValid (bounds digits) (C.decodedList i) ((valid_iff digits _).mp (C.decodedList_spec i).1)

theorem decodedBox_toList (i : Fin C.table.size) : toList (C.decodedBox i) = C.decodedList i :=
  toList_fromValid _ _ _

theorem decodedBox_mem (i : Fin C.table.size) : C.decodedBox i ∈ fiber digits r := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, C.decodedBox_toList]
  exact (C.decodedList_spec i).2

theorem decodedBox_injective : Function.Injective C.decodedBox := by
  intro i j hij
  have hl := congrArg toList hij
  rw [C.decodedBox_toList, C.decodedBox_toList] at hl
  obtain ⟨z, hz, hu⟩ := (numeric_unrank_bijection digits r _).mp (C.decodedList_spec i)
  have hi : i.val < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) ∧
      unrankNumbers digits r i.val = some (C.decodedList i) :=
    ⟨lt_of_lt_of_eq i.isLt C.table_size, (C.decoder_eq i.val).symm.trans (C.decodedList_eq i)⟩
  have hj : j.val < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) ∧
      unrankNumbers digits r j.val = some (C.decodedList i) := by
    refine ⟨lt_of_lt_of_eq j.isLt C.table_size, ?_⟩
    rw [hl]
    exact (C.decoder_eq j.val).symm.trans (C.decodedList_eq j)
  exact Fin.ext ((hu i.val hi).trans (hu j.val hj).symm)

theorem decodedBox_complete (x : Box (bounds digits)) (hx : x ∈ fiber digits r) :
    ∃ i, C.decodedBox i = x := by
  have hkey : numericKey digits (toList x) = r := (Finset.mem_filter.mp hx).2
  obtain ⟨z, ⟨hz, he⟩, _⟩ := (numeric_unrank_bijection digits r (toList x)).mp
    ⟨toList_digit_valid digits x, hkey⟩
  let i : Fin C.table.size := ⟨z, lt_of_lt_of_eq hz C.table_size.symm⟩
  refine ⟨i, ?_⟩
  apply toList_injective (bounds digits)
  rw [C.decodedBox_toList]
  have hdec : unrankNumbers digits r i.val = some (C.decodedList i) :=
    (C.decoder_eq i.val).symm.trans (C.decodedList_eq i)
  exact Option.some.inj (hdec.symm.trans he)

/-- Complete executable rank access used by the dense collision procedure. -/
def ranked : Ranked (fiber digits r) where
  size := C.table.size
  decode := C.decodedBox
  decode_mem := C.decodedBox_mem
  injective := C.decodedBox_injective
  complete := C.decodedBox_complete

end Certified

def preparedRanked (digits : List (List (Place p))) (r : ZMod p) : Ranked (fiber digits r) :=
  (prepareCertified digits r).ranked

end PESS.CountingBox
