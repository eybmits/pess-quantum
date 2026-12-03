module
public import PESS.CountingDigits
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Numerical bounded digits and the concrete bin decoder

This module connects the bit-state table implementation to numerical digit
vectors. A digit's inclusive maximum is the numeric value of its bound word.
`encodeBits` and `parseBits` are executable; their inverses are proved.
-/

namespace PESS.CountingEncoding

open PESS.CountingDigits

/-- Fixed-length canonical binary encoding, most significant bit first. -/
def encodeBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decide (2 ^ k ≤ n) :: encodeBits k (n % 2 ^ k)

theorem encodeBits_length (k n : ℕ) : (encodeBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeBits, ih]

theorem encodeBits_value (k n : ℕ) (hn : n < 2 ^ k) : value (encodeBits k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have hz : n = 0 := by omega
    simp [hz, encodeBits, value]
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    simp only [encodeBits, value, encodeBits_length ]
    rw [ih _ (Nat.mod_lt _ hp)]
    have hn' : n < 2 ^ k * 2 := by simpa [pow_succ] using hn
    by_cases h : 2 ^ k ≤ n
    · simp [h]
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa [h] using Nat.mod_eq_of_lt (show n < 2 ^ k by omega)

theorem value_injective_same_length (xs ys : List Bool) (hlen : xs.length = ys.length)
    (hval : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => have : ys = [] := List.length_eq_zero_iff.mp hlen.symm; exact this.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hx := value_lt xs
      have hy := value_lt ys
      rw [hlen'] at hx
      cases x <;> cases y <;> simp only [value, Bool.false_eq_true, ite_false,
        ite_true, zero_add, hlen'] at hval
      · exact congrArg (false :: ·) (ih ys hlen' hval)
      · omega
      · omega
      · exact congrArg (true :: ·) (ih ys hlen' (Nat.add_left_cancel hval))

theorem encodeBits_value_inverse (bits : List Bool) :
    encodeBits bits.length (value bits) = bits := by
  apply value_injective_same_length
  · exact encodeBits_length _ _
  · exact encodeBits_value _ _ (value_lt bits)

variable {p : ℕ} [NeZero p]

def bitLength (digits : List (List (Place p))) : ℕ := (digits.map List.length).sum

/-- Parse a flat word at the fixed input digit boundaries. -/
def parseBits : List (List (Place p)) → List Bool → List (List Bool)
  | [], _ => []
  | d :: ds, word => word.take d.length :: parseBits ds (word.drop d.length)

omit [NeZero p] in
theorem parseBits_correct (digits : List (List (Place p))) (word : List Bool)
    (hlen : word.length = bitLength digits) :
    List.Forall₂ (fun d b => b.length = d.length) digits (parseBits digits word) ∧
      (parseBits digits word).flatten = word := by
  induction digits generalizing word with
  | nil =>
    have hw : word = [] := List.length_eq_zero_iff.mp hlen
    simp [parseBits, hw]
  | cons d ds ih =>
    have hsum : word.length = d.length + bitLength ds := hlen
    have hle : d.length ≤ word.length := by omega
    have htail : (word.drop d.length).length = bitLength ds := by
      simp only [List.length_drop]
      omega
    obtain ⟨ha, hf⟩ := ih _ htail
    constructor
    · exact List.Forall₂.cons (by simp [List.length_take, Nat.min_eq_left hle]) ha
    · simpa only [parseBits, List.flatten_cons, hf] using List.take_append_drop d.length word

omit [NeZero p] in
theorem parseBits_flatten (digits : List (List (Place p))) (bits : List (List Bool))
    (hlen : List.Forall₂ (fun d b => b.length = d.length) digits bits) :
    parseBits digits bits.flatten = bits := by
  induction hlen with
  | nil => rfl
  | @cons d b ds bs h hb ih =>
    simpa [parseBits, ← h] using congrArg (b :: ·) ih

omit [NeZero p] in
theorem aligned_flatten_length (digits : List (List (Place p))) (bits : List (List Bool))
    (hlen : List.Forall₂ (fun d b => b.length = d.length) digits bits) :
    bits.flatten.length = bitLength digits := by
  induction hlen with
  | nil => rfl
  | @cons d b ds bs h ht ih =>
    simpa only [List.flatten_cons, List.length_append, bitLength, List.map_cons, List.sum_cons, h]
      using congrArg (fun z => d.length + z) ih

theorem boxSteps_length (digits : List (List (Place p))) :
    (boxSteps digits).length = bitLength digits := by
  have hd : ∀ d : List (Place p), (digitSteps d).length = d.length := by
    intro d
    cases d <;> simp [digitSteps]
  simp [boxSteps, List.length_flatMap, hd, bitLength]

/-- Canonical word for every numerical digit, using that coordinate's fixed length. -/
def encodeNumbers (digits : List (List (Place p))) (xs : List ℕ) : List (List Bool) :=
  List.zipWith (fun d x => encodeBits d.length x) digits xs

/-- The actual bounded numerical domain, with inclusive maxima encoded in the input. -/
def Valid (digits : List (List (Place p))) (xs : List ℕ) : Prop :=
  List.Forall₂ (fun d x => x ≤ value (d.map Prod.fst)) digits xs

/-- The bit-additive input key evaluated on canonical numerical digit encodings. -/
def numericKey (digits : List (List (Place p))) (xs : List ℕ) : ZMod p :=
  boxKey digits (encodeNumbers digits xs)

omit [NeZero p] in
theorem encodeNumbers_valid (digits : List (List (Place p))) (xs : List ℕ)
    (hx : Valid digits xs) :
    List.Forall₂ (fun d b => b.length = d.length) digits (encodeNumbers digits xs) ∧
    (encodeNumbers digits xs).map value = xs ∧
    List.Forall₂ (fun d b => value b ≤ value (d.map Prod.fst)) digits (encodeNumbers digits xs) := by
  induction hx with
  | nil => simp [encodeNumbers]
  | @cons d x ds xs h hx ih =>
    have hlt : x < 2 ^ d.length := by
      simpa using h.trans_lt (value_lt (d.map Prod.fst))
    rcases ih with ⟨ha, hv, hb⟩
    simp only [encodeNumbers, List.zipWith_cons_cons, List.map_cons]
    refine ⟨List.Forall₂.cons (encodeBits_length _ _) ha, ?_, ?_⟩
    · change value (encodeBits d.length x) :: (encodeNumbers ds xs).map value = x :: xs
      rw [encodeBits_value _ _ hlt, hv]
    · exact List.Forall₂.cons (by simpa [encodeBits_value _ _ hlt]) hb

omit [NeZero p] in
theorem encodeNumbers_map_value (digits : List (List (Place p))) (bits : List (List Bool))
    (hlen : List.Forall₂ (fun d b => b.length = d.length) digits bits) :
    encodeNumbers digits (bits.map value) = bits := by
  induction hlen with
  | nil => rfl
  | @cons d b ds bs h ht ih =>
    simp only [encodeNumbers, List.map_cons, List.zipWith_cons_cons]
    rw [← h, encodeBits_value_inverse]
    exact congrArg (b :: ·) ih

omit [NeZero p] in
theorem valid_map_value (digits : List (List (Place p))) (bits : List (List Bool))
    (hb : List.Forall₂ (fun d b => value b ≤ value (d.map Prod.fst)) digits bits) :
    Valid digits (bits.map value) := by
  induction hb with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- Convert the actual table decoder's bits back to numerical digit values. -/
def unrankNumbers (digits : List (List (Place p))) (r : ZMod p) (z : ℕ) : Option (List ℕ) :=
  (CountingAutomaton.unrank terminal (boxSteps digits) (stateEquiv p (false, r)) z).map
    fun word => (parseBits digits word).map value

omit [NeZero p] in
/-- An accepted word consumes exactly the finite transition list. -/
theorem accepts_length {q : ℕ} (accept : Fin q → Bool)
    (steps : List (CountingAutomaton.Step q)) (s : Fin q) (word : List Bool)
    (h : CountingAutomaton.accepts accept steps s word = true) : word.length = steps.length := by
  induction steps generalizing s word with
  | nil => cases word <;> simp_all [CountingAutomaton.accepts]
  | cons t ts ih =>
    cases word with
    | nil => simp [CountingAutomaton.accepts] at h
    | cons b bs =>
      simp only [CountingAutomaton.accepts] at h
      cases ht : t s b with
      | none => simp [ht] at h
      | some v =>
        simp only [ht] at h
        simpa using ih v bs h

/-- Exact witness reconstruction for any successfully decoded numerical tuple. -/
theorem unrankNumbers_witness (digits : List (List (Place p))) (r : ZMod p)
    (z : ℕ) (xs : List ℕ) (h : unrankNumbers digits r z = some xs) :
    ∃ word,
      CountingAutomaton.unrank terminal (boxSteps digits) (stateEquiv p (false, r)) z = some word ∧
      Valid digits xs ∧ numericKey digits xs = r ∧
      (encodeNumbers digits xs).flatten = word := by
  unfold unrankNumbers at h
  obtain ⟨word, hw, hxs⟩ := Option.map_eq_some_iff.mp h
  have ha := (CountingAutomaton.mem_words_iff_accepts terminal (boxSteps digits)
    (stateEquiv p (false, r)) word).mp
    (CountingAutomaton.unrank_sound terminal (boxSteps digits) (stateEquiv p (false, r)) z word hw)
  have hlen : word.length = bitLength digits := by
    rw [← boxSteps_length]
    exact accepts_length _ _ _ _ ha
  obtain ⟨halign, hflat⟩ := parseBits_correct digits word hlen
  have hb := (accepts_box_iff digits (parseBits digits word) halign (false, r)).mp
    (by simpa only [hflat] using ha)
  refine ⟨word, hw, ?_, ?_, ?_⟩
  · rw [← hxs]
    exact valid_map_value digits _ hb.1
  · rw [← hxs]
    unfold numericKey
    rw [encodeNumbers_map_value digits _ halign]
    exact hb.2
  · rw [← hxs, encodeNumbers_map_value digits _ halign]
    exact hflat

/-- Complete bijection between valid ranks and numerical bounded-digit fiber elements. -/
theorem numeric_unrank_bijection (digits : List (List (Place p))) (r : ZMod p) (xs : List ℕ) :
    (Valid digits xs ∧ numericKey digits xs = r) ↔
      ∃! z : ℕ,
        z < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) ∧
        unrankNumbers digits r z = some xs := by
  constructor
  · rintro ⟨hvalid, hkey⟩
    obtain ⟨halign, hvalues, hbounds⟩ := encodeNumbers_valid digits xs hvalid
    obtain ⟨z, ⟨hz, hword⟩, _⟩ :=
      (box_unrank_bijection digits (encodeNumbers digits xs) halign r).mp ⟨hbounds, hkey⟩
    have hnum : unrankNumbers digits r z = some xs := by
      simp only [unrankNumbers, hword, Option.map_some]
      rw [parseBits_flatten digits _ halign, hvalues]
    refine ⟨z, ⟨hz, hnum⟩, ?_⟩
    intro y hy
    obtain ⟨word, hw, _, _, hcanonical⟩ := unrankNumbers_witness digits r y xs hy.2
    rw [← hcanonical] at hw
    exact CountingAutomaton.unrank_injective terminal (boxSteps digits)
      (stateEquiv p (false, r)) y z hy.1 (hw.trans hword.symm)
  · rintro ⟨z, hz, _⟩
    obtain ⟨_, _, hvalid, hkey, _⟩ := unrankNumbers_witness digits r z xs hz.2
    exact ⟨hvalid, hkey⟩

theorem numeric_unrank_none_iff (digits : List (List (Place p))) (r : ZMod p) (z : ℕ) :
    unrankNumbers digits r z = none ↔
      CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) ≤ z := by
  simp only [unrankNumbers, Option.map_eq_none_iff]
  exact CountingAutomaton.unrank_eq_none_iff _ _ _ _

/-- All valid indices return an actual numerical tuple in the requested fiber. -/
theorem numeric_unrank_total (digits : List (List (Place p))) (r : ZMod p) (z : ℕ)
    (hz : z < CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r))) :
    ∃ xs, unrankNumbers digits r z = some xs ∧ Valid digits xs ∧ numericKey digits xs = r := by
  have hn : unrankNumbers digits r z ≠ none := by
    intro he
    have hbad := (numeric_unrank_none_iff digits r z).mp he
    omega
  cases he : unrankNumbers digits r z with
  | none => exact (hn he).elim
  | some xs =>
    obtain ⟨_, _, hv, hk, _⟩ := unrankNumbers_witness digits r z xs he
    exact ⟨xs, rfl, hv, hk⟩

/-- Standard place increments for one weighted numerical digit. -/
def ordinaryDigit (a : ZMod p) : List Bool → List (Place p)
  | [] => []
  | b :: bs => (b, a * 2 ^ bs.length) :: ordinaryDigit a bs

omit [NeZero p] in
theorem ordinaryDigit_bounds (a : ZMod p) (bounds : List Bool) :
    (ordinaryDigit a bounds).map Prod.fst = bounds := by
  induction bounds with
  | nil => rfl
  | cons b bs ih => simpa [ordinaryDigit] using congrArg (b :: ·) ih

omit [NeZero p] in
theorem ordinaryDigit_length (a : ZMod p) (bounds : List Bool) :
    (ordinaryDigit a bounds).length = bounds.length := by
  have h := congrArg List.length (ordinaryDigit_bounds a bounds)
  simpa using h

omit [NeZero p] in
theorem ordinaryDigit_key (a : ZMod p) (bounds bits : List Bool)
    (hlen : bits.length = bounds.length) :
    key (ordinaryDigit a bounds) bits = (value bits : ZMod p) * a := by
  induction bounds generalizing bits with
  | nil => have hb : bits = [] := List.length_eq_zero_iff.mp hlen; simp [hb, ordinaryDigit, key, value]
  | cons b bs ih =>
    cases bits with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = bs.length := by simpa using hlen
      cases x <;> simp [ordinaryDigit, key, value, hlen', ih xs hlen']
      ring

/-- Encode a list of weights with inclusive numerical upper bounds. -/
def ordinaryBox (input : List (ZMod p × ℕ)) : List (List (Place p)) :=
  input.map fun a => ordinaryDigit a.1 (encodeBits a.2.size a.2)

def weightedKey (input : List (ZMod p × ℕ)) (xs : List ℕ) : ZMod p :=
  (List.zipWith (fun a x => (x : ZMod p) * a.1) input xs).sum

omit [NeZero p] in
theorem ordinaryBox_valid (input : List (ZMod p × ℕ)) (xs : List ℕ) :
    Valid (ordinaryBox input) xs ↔ List.Forall₂ (fun a x => x ≤ a.2) input xs := by
  induction input generalizing xs with
  | nil => cases xs <;> simp [Valid, ordinaryBox]
  | cons a as ih =>
    cases xs with
    | nil => simp [Valid, ordinaryBox]
    | cons x xs =>
      have hval : value (encodeBits a.2.size a.2) = a.2 :=
        encodeBits_value _ _ (Nat.lt_size_self a.2)
      simpa [Valid, ordinaryBox, ordinaryDigit_bounds, hval] using and_congr Iff.rfl (ih xs)

omit [NeZero p] in
theorem ordinaryBox_key (input : List (ZMod p × ℕ)) (xs : List ℕ)
    (hx : List.Forall₂ (fun a x => x ≤ a.2) input xs) :
    numericKey (ordinaryBox input) xs = weightedKey input xs := by
  induction hx with
  | nil => simp [numericKey, ordinaryBox, boxKey, encodeNumbers, weightedKey]
  | @cons a x as xs h hx ih =>
    have hlen : (ordinaryDigit a.1 (encodeBits a.2.size a.2)).length = a.2.size := by
      rw [ordinaryDigit_length, encodeBits_length]
    have hlt : x < 2 ^ a.2.size := h.trans_lt (Nat.lt_size_self a.2)
    simp only [numericKey, ordinaryBox, List.map_cons, encodeNumbers, List.zipWith_cons_cons,
      boxKey, List.sum_cons, weightedKey]
    rw [ordinaryDigit_key _ _ _ (by simp [encodeBits_length, hlen])]
    rw [hlen, encodeBits_value _ _ hlt]
    exact congrArg ((x : ZMod p) * a.1 + ·) ih

/-- End-to-end functional correctness of the concrete modular counting/unranking subroutine. -/
theorem weighted_box_unrank_bijection (input : List (ZMod p × ℕ))
    (r : ZMod p) (xs : List ℕ) :
    (List.Forall₂ (fun a x => x ≤ a.2) input xs ∧ weightedKey input xs = r) ↔
      ∃! z : ℕ,
        z < CountingAutomaton.count terminal (boxSteps (ordinaryBox input))
          (stateEquiv p (false, r)) ∧
        unrankNumbers (ordinaryBox input) r z = some xs := by
  rw [← numeric_unrank_bijection]
  constructor
  · rintro ⟨hv, hk⟩
    exact ⟨(ordinaryBox_valid input xs).mpr hv, (ordinaryBox_key input xs hv).trans hk⟩
  · rintro ⟨hv, hk⟩
    have h := (ordinaryBox_valid input xs).mp hv
    exact ⟨h, (ordinaryBox_key input xs h).symm.trans hk⟩

/-- Materialized fixed table and metadata for repeated queries in one residue bin. -/
structure PreparedBin (p : ℕ) where
  digits : List (List (Place p))
  rows : List (CountingAutomaton.Row (2 * p))
  start : Fin (2 * p)
  size : ℕ

/-- Build the suffix rows once; later decoding never calls the compiler. -/
def prepareBin (digits : List (List (Place p))) (r : ZMod p) : PreparedBin p :=
  let c := CountingAutomaton.compile terminal (boxSteps digits)
  let start := stateEquiv p (false, r)
  { digits := digits, rows := c.2, start := start, size := c.1[start] }

def decodePrepared (bin : PreparedBin p) (z : ℕ) : Option (List ℕ) :=
  (CountingAutomaton.unrankFrom terminal (boxSteps bin.digits) bin.rows bin.start z).map
    fun word => (parseBits bin.digits word).map value

theorem prepared_decode_eq (digits : List (List (Place p))) (r : ZMod p) (z : ℕ) :
    decodePrepared (prepareBin digits r) z = unrankNumbers digits r z := rfl

theorem prepared_size_eq (digits : List (List (Place p))) (r : ZMod p) :
    (prepareBin digits r).size =
      CountingAutomaton.count terminal (boxSteps digits) (stateEquiv p (false, r)) :=
  CountingAutomaton.compile_correct _ _ _

/-- Main subroutine endpoint: the fixed materialized table bijects its ranks with the fiber. -/
theorem prepared_bin_bijection (digits : List (List (Place p))) (r : ZMod p) (xs : List ℕ) :
    (Valid digits xs ∧ numericKey digits xs = r) ↔
      ∃! z : ℕ, z < (prepareBin digits r).size ∧
        decodePrepared (prepareBin digits r) z = some xs := by
  simp only [prepared_size_eq, prepared_decode_eq]
  exact numeric_unrank_bijection digits r xs

/-- The stored suffix table has exactly `ell` rows of `2*p` natural counters. -/
theorem prepared_rows_count (digits : List (List (Place p))) (r : ZMod p) :
    ((prepareBin digits r).rows.map fun row => row.size).sum = bitLength digits * (2 * p) := by
  simp [prepareBin, CountingAutomaton.compile_rows, boxSteps_length]

/-- Every prepared-table counter uses at most the input bit length plus one bits. -/
theorem prepared_counts_bound (digits : List (List (Place p))) (r : ZMod p)
    (row : CountingAutomaton.Row (2 * p)) (hrow : row ∈ (prepareBin digits r).rows)
    (s : Fin (2 * p)) : row[s] ≤ 2 ^ bitLength digits := by
  rw [← boxSteps_length]
  exact CountingAutomaton.all_rows_bounded terminal (boxSteps digits) row
    (List.mem_cons_of_mem _ hrow) s

end PESS.CountingEncoding
