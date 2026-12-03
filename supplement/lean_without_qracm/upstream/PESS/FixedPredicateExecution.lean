module

public import PESS.CountingRankerCost
public import PESS.DenseAlgorithmRankOracle
public import PESS.DenseAlgorithmBinExecution
public import PESS.FixedMemory

@[expose] public section

/-!
# Concrete decoding and fixed-key dictionary predicates

Every arithmetic or list operation below is instrumented along its actual
execution. A fixed table of signed keys is materialized once; coherent
queries use that captured table. The final bound has no arbitrary-function
efficiency premise. These are word-operation counts, with coherent record
reads as in the manuscript; native-gate lowering is a separate layer.
-/

namespace PESS.FixedPredicateExecution

open scoped BigOperators
open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CountingBitAdditive PESS.DenseAlgorithmRanked PESS.SortedDictionary

set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

/-- Evaluate one bit word, charging list length, shift, selection and addition. -/
def valueWithCost : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | b :: bs =>
      let r := valueWithCost bs
      ((if b then 2 ^ bs.length else 0) + r.1, r.2 + bs.length + 3)

theorem value_output (bits : List Bool) : (valueWithCost bits).1 = PESS.CountingDigits.value bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp only [valueWithCost, PESS.CountingDigits.value, ih]

theorem value_work (bits : List Bool) : (valueWithCost bits).2 ≤ 3 * (bits.length + 1) ^ 2 := by
  induction bits with
  | nil => simp [valueWithCost]
  | cons b bs ih => simp only [valueWithCost, List.length_cons]; nlinarith

/-- The numerical decoder's actual fixed-boundary parse, including both list traversals. -/
def numbersWithCost {p : ℕ} : List (List (Place p)) → List Bool → List ℕ × ℕ
  | [], _ => ([], 1)
  | d :: ds, word =>
      let first := valueWithCost (word.take d.length)
      let rest := numbersWithCost ds (word.drop d.length)
      (first.1 :: rest.1, first.2 + rest.2 + 3 * d.length + 3)

theorem numbers_output {p : ℕ} (digits : List (List (Place p))) (word : List Bool) :
    (numbersWithCost digits word).1 = (parseBits digits word).map PESS.CountingDigits.value := by
  induction digits generalizing word with
  | nil => rfl
  | cons d ds ih => simp only [numbersWithCost, parseBits, List.map_cons, value_output, ih]

theorem numbers_work {p : ℕ} (digits : List (List (Place p))) (word : List Bool) :
    (numbersWithCost digits word).2 ≤ 10 * (bitLength digits + digits.length + 1) ^ 2 := by
  induction digits generalizing word with
  | nil => simp [numbersWithCost, bitLength]
  | cons d ds ih =>
      have hv := value_work (word.take d.length)
      have hlen : (word.take d.length).length ≤ d.length := by simp
      have hs : ((word.take d.length).length + 1) ^ 2 ≤ (d.length + 1) ^ 2 := by gcongr
      have hr := ih (word.drop d.length)
      have hsq : d.length + 1 ≤ (d.length + 1) ^ 2 := by nlinarith
      have hadd : (d.length + 1) ^ 2 + (bitLength ds + ds.length + 1) ^ 2 ≤
          (d.length + bitLength ds + ds.length + 2) ^ 2 := by
        nlinarith [Nat.zero_le ((d.length + 1) * (bitLength ds + ds.length + 1))]
      simp only [numbersWithCost, bitLength, List.map_cons, List.sum_cons, List.length_cons] at *
      nlinarith

def decodeWithCost {p : ℕ} [NeZero p] (bin : PreparedBin p) (z : ℕ) : Option (List ℕ) × ℕ :=
  let r := PESS.CountingCost.unrankWithCost terminal (boxSteps bin.digits) bin.rows bin.start z
  match r.1 with
  | none => (none, r.2 + 1)
  | some bits =>
      let n := numbersWithCost bin.digits bits
      (some n.1, r.2 + n.2 + 1)

theorem decode_output {p : ℕ} [NeZero p] (bin : PreparedBin p) (z : ℕ) :
    (decodeWithCost bin z).1 = decodePrepared bin z := by
  unfold decodeWithCost decodePrepared
  rw [← PESS.CountingCost.unrank_output]
  dsimp only
  split <;> simp_all only [Option.map_none, Option.map_some, numbers_output]

theorem decode_work {p : ℕ} [NeZero p] (bin : PreparedBin p) (z : ℕ) :
    (decodeWithCost bin z).2 ≤ 20 * (bitLength bin.digits + bin.digits.length + 1) ^ 2 := by
  have hr := PESS.CountingCost.prepared_query_work bin z
  have hs := Nat.le_self_pow (by decide : 2 ≠ 0) (bitLength bin.digits + bin.digits.length + 1)
  unfold decodeWithCost
  dsimp only
  split
  · dsimp only
    omega
  · rename_i bits he
    have hn := numbers_work bin.digits bits
    dsimp only
    omega

/-- Canonical encoding by fixed many word comparisons, remainders and bit constructors. -/
def encodeWithCost : ℕ → ℕ → List Bool × ℕ
  | 0, _ => ([], 1)
  | k + 1, n =>
      let r := encodeWithCost k (n % 2 ^ k)
      (decide (2 ^ k ≤ n) :: r.1, r.2 + 5)

theorem encode_output (k n : ℕ) : (encodeWithCost k n).1 = encodeBits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [encodeWithCost, encodeBits, ih]

theorem encode_work (k n : ℕ) : (encodeWithCost k n).2 = 5 * k + 1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [encodeWithCost, ih]; omega

def placeWithCost : List (Bool × ℤ) → List Bool → ℤ × ℕ
  | [], _ => (0, 1)
  | _ :: _, [] => (0, 1)
  | a :: as, b :: bs =>
      let r := placeWithCost as bs
      ((if b then a.2 else 0) + r.1, r.2 + 3)

theorem place_output (d : List (Bool × ℤ)) (bits : List Bool) :
    (placeWithCost d bits).1 = placeKey d bits := by
  induction d generalizing bits with
  | nil => rfl
  | cons a as ih => cases bits <;> simp only [placeWithCost, placeKey, ih]

theorem place_work (d : List (Bool × ℤ)) (bits : List Bool) :
    (placeWithCost d bits).2 ≤ 3 * d.length + 1 := by
  induction d generalizing bits with
  | nil => simp [placeWithCost]
  | cons a as ih =>
    cases bits with
    | nil => simp [placeWithCost]
    | cons b bs => have h := ih bs; simp only [placeWithCost, List.length_cons]; omega

/-- The original signed bit-additive key, evaluated from its literal numerical digit list. -/
def keyWithCost : Program → List ℕ → ℤ × ℕ
  | [], _ => (0, 1)
  | _ :: _, [] => (0, 1)
  | d :: ds, x :: xs =>
      let bits := encodeWithCost d.length x
      let first := placeWithCost d bits.1
      let rest := keyWithCost ds xs
      (first.1 + rest.1, bits.2 + first.2 + rest.2 + d.length + 3)

theorem key_output (program : Program) (xs : List ℕ) :
    (keyWithCost program xs).1 = listKey program xs := by
  induction program generalizing xs with
  | nil => simp [keyWithCost, listKey]
  | cons d ds ih => cases xs <;> simp [keyWithCost, listKey, place_output, encode_output, ih]

theorem key_work (program : Program) (xs : List ℕ) :
    (keyWithCost program xs).2 ≤ 10 * PESS.CountingResource.programBits program + 5 * program.length + 1 := by
  induction program generalizing xs with
  | nil => simp [keyWithCost, PESS.CountingResource.programBits]
  | cons d ds ih =>
    cases xs with
    | nil => simp [keyWithCost, PESS.CountingResource.programBits]
    | cons x xs =>
        have hfirst := place_work d (encodeWithCost d.length x).1
        have hrest := ih xs
        simp only [keyWithCost, encode_work, PESS.CountingResource.programBits,
          List.map_cons, List.sum_cons, List.length_cons] at *
        omega

/-- A literal fixed-record binary search. Each nonempty branch is padded to
eight word instructions: its bound test, midpoint arithmetic, read, two
comparisons and new-bound arithmetic. Only the retained vector is read. -/
def fixedSearch {N : ℕ} (keys : Vector ℤ N) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) : PESS.FixedLookup.Result N × ℕ :=
  if hn : len = 0 then (⟨none, 0⟩, 1)
  else
    let mid : Fin N := ⟨lo + len / 2, by
      have : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      omega⟩
    let entry := keys[mid]
    if target = entry then (⟨some mid, 1⟩, 8)
    else if target < entry then
      let next := fixedSearch keys target lo (len / 2) (by omega)
      (⟨next.1.index, next.1.probes + 1⟩, next.2 + 8)
    else
      let next := fixedSearch keys target (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
      (⟨next.1.index, next.1.probes + 1⟩, next.2 + 8)
termination_by len
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
  · omega

theorem fixedSearch_output {N : ℕ} (keys : Vector ℤ N) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) :
    (fixedSearch keys target lo len hbound).1 =
      PESS.FixedLookup.search (fun i => keys[i]) target lo len hbound := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
      by_cases hn : len = 0
      · subst len
        simp [fixedSearch, PESS.FixedLookup.search]
      rw [fixedSearch, PESS.FixedLookup.search, dif_neg hn, dif_neg hn]
      dsimp only
      split_ifs with heq hlt
      · rfl
      · dsimp only
        rw [ih (len / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      · dsimp only
        rw [ih (len - len / 2 - 1) (by omega)]

theorem fixedSearch_work {N : ℕ} (keys : Vector ℤ N) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) :
    (fixedSearch keys target lo len hbound).2 ≤
      8 * (fixedSearch keys target lo len hbound).1.probes + 1 := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
      by_cases hn : len = 0
      · subst len
        simp [fixedSearch]
      rw [fixedSearch, dif_neg hn]
      dsimp only
      split_ifs with heq hlt
      · simp
      · dsimp only
        have hh := ih (len / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) lo (by omega)
        omega
      · dsimp only
        have hh := ih (len - len / 2 - 1) (by omega) (lo + len / 2 + 1) (by omega)
        omega

def fixedLookup {N : ℕ} (keys : Vector ℤ N) (target : ℤ) : PESS.FixedLookup.Result N × ℕ :=
  fixedSearch keys target 0 N (by omega)

theorem fixedLookup_output {N : ℕ} (keys : Vector ℤ N) (target : ℤ) :
    (fixedLookup keys target).1 = PESS.FixedLookup.lookup (fun i => keys[i]) target :=
  fixedSearch_output keys target 0 N (by omega)

theorem fixedLookup_work {N : ℕ} (keys : Vector ℤ N) (target : ℤ) :
    (fixedLookup keys target).2 ≤ 8 * (N.log2 + 1) + 1 := by
  have h := fixedSearch_work keys target 0 N (by omega)
  have hp := PESS.FixedLookup.lookup_probe_bound (fun i => keys[i]) target
  change (fixedLookup keys target).2 ≤ 8 * (fixedLookup keys target).1.probes + 1 at h
  rw [fixedLookup_output] at h
  omega

section CapturedBin

variable {p : ℕ} [NeZero p] (program : Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def descriptionSize : ℕ := PESS.CountingResource.programBits program + program.length + 1

def signedKey (x : Box (CountingBox.bounds (reduced p program))) : ℤ := listKey program (toList x)

/-- No constructor is called in this query: `C.table` is the retained table. -/
def rankKeyWithCost (z : C.ranked.Rank) : ℤ × ℕ :=
  if z.val < C.table.size then
    let d := decodeWithCost C.table z.val
    match d.1 with
    | none => (0, d.2 + 2)
    | some xs =>
        let k := keyWithCost program xs
        (k.1, d.2 + k.2 + 2)
  else (0, 1)

theorem rankKey_output (z : C.ranked.Rank) :
    (rankKeyWithCost program C z).1 = C.ranked.rankKey (signedKey program) z := by
  change (rankKeyWithCost program C z).1 =
    if hz : z.val < C.table.size then signedKey program (C.decodedBox ⟨z.val, hz⟩) else 0
  by_cases hz : z.val < C.table.size
  · have hd := C.decodedList_eq ⟨z.val, hz⟩
    rw [← decode_output] at hd
    simp only [rankKeyWithCost, hz, ↓reduceIte, ↓reduceDIte, hd, key_output,
      signedKey, C.decodedBox_toList]
  · simp only [rankKeyWithCost, hz, ↓reduceIte, ↓reduceDIte]

theorem rankKey_work (z : C.ranked.Rank) :
    (rankKeyWithCost program C z).2 ≤ 40 * descriptionSize program ^ 2 := by
  have hbits : bitLength C.table.digits = PESS.CountingResource.programBits program := by
    rw [C.table_eq]
    exact PESS.CountingRankerCost.reduced_bitLength program
  have hlen : C.table.digits.length = program.length := by
    rw [C.table_eq]
    simp [prepareBin, reduced]
  have hd := decode_work C.table z.val
  rw [hbits, hlen] at hd
  unfold rankKeyWithCost
  split_ifs
  · dsimp only
    split
    · dsimp only; unfold descriptionSize; nlinarith
    · rename_i xs he
      have hk := key_work program xs
      dsimp only
      unfold descriptionSize
      nlinarith
  · simp only
    unfold descriptionSize
    nlinarith

/-- Every retained dictionary record is explicitly extended by its computed signed key. -/
def materialize (table : Prepared C.ranked.Rank) : Vector ℤ table.data.size × ℕ :=
  let entries := Vector.ofFn (fun i : Fin table.data.size => rankKeyWithCost program C table.data[i])
  (entries.map Prod.fst, (∑ i : Fin table.data.size, entries[i].2) + table.data.size)

theorem materialize_entry (table : Prepared C.ranked.Rank) (i : Fin table.data.size) :
    (materialize program C table).1[i] = tableKey (C.ranked.rankKey (signedKey program)) table i := by
  simp only [materialize, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn,
    tableKey, rankKey_output]

theorem materialize_work (table : Prepared C.ranked.Rank) :
    (materialize program C table).2 ≤ table.data.size * (40 * descriptionSize program ^ 2 + 1) := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin table.data.size))) =>
    rankKey_work program C table.data[i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.getElem_fin] at hs
  dsimp only [materialize]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  nlinarith

/-- The signed key is a stored field of each fixed dictionary record. Its
specification is proof-only and is never evaluated by a query. -/
structure CapturedDictionary (table : Prepared C.ranked.Rank) where
  keys : Vector ℤ table.data.size
  key_eq : ∀ i, keys[i] = tableKey (C.ranked.rankKey (signedKey program)) table i

def capture (table : Prepared C.ranked.Rank) : CapturedDictionary program C table where
  keys := (materialize program C table).1
  key_eq := materialize_entry program C table

/-- A query contains a numerical bound check, one concrete bin decoder/key
evaluation, the fixed-key binary search, and a rank-inequality check. -/
def recoverWithCost (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (z : C.ranked.Rank) :
    Option (C.ranked.Rank × C.ranked.Rank) × ℕ :=
  if z.val < C.table.size then
    let key := rankKeyWithCost program C z
    let found := fixedLookup captured.keys key.1
    let result := (found.1.index.map (fun i => table.data[i])).bind
      (fun t => if z = t then none else some (z, t))
    (result, key.2 + found.2 + 5)
  else (none, 1)

theorem recover_output (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (z : C.ranked.Rank) :
    (recoverWithCost program C table captured z).1 =
      PESS.DenseAlgorithmRankOracle.recover C.ranked (signedKey program) table z := by
  have hf : (fun i => captured.keys[i]) = tableKey (C.ranked.rankKey (signedKey program)) table :=
    funext captured.key_eq
  change (recoverWithCost program C table captured z).1 =
    if z.val < C.table.size then
      (lookup (C.ranked.rankKey (signedKey program)) table
        (C.ranked.rankKey (signedKey program) z)).bind
          (fun t => if z = t then none else some (z, t)) else none
  by_cases hz : z.val < C.table.size
  · simp only [recoverWithCost, hz, ↓reduceIte, fixedLookup_output, rankKey_output, hf, lookup]
  · simp only [recoverWithCost, hz, ↓reduceIte]

theorem recover_work (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (z : C.ranked.Rank) :
    (recoverWithCost program C table captured z).2 ≤
      40 * descriptionSize program ^ 2 + 8 * (table.data.size.log2 + 1) + 6 := by
  have hk := rankKey_work program C z
  have hf := fixedLookup_work captured.keys (rankKeyWithCost program C z).1
  unfold recoverWithCost
  split_ifs <;> dsimp only <;> omega

def predicate (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (z : C.ranked.Rank) : Bool :=
  (recoverWithCost program C table captured z).1.isSome

theorem predicate_output (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (z : C.ranked.Rank) :
    predicate program C table captured z =
      (PESS.DenseAlgorithmBin.recoverPrepared (C.ranked.rankKey (signedKey program))
        C.ranked.validRanks table z).isSome := by
  simp only [predicate, recover_output, PESS.DenseAlgorithmRankOracle.recover_refines]

/-- Substitution of the concrete captured-record predicate preserves the
actual finite-iteration amplification/Born law used by the dense solver. -/
theorem searchLaw_eq (table : Prepared C.ranked.Rank)
    (captured : CapturedDictionary program C table) (iterations : ℕ) :
    PESS.SearchTrace.searchLawAt (predicate program C table captured) iterations =
      PESS.SearchTrace.searchLawAt
        (fun z => (PESS.DenseAlgorithmBin.recoverPrepared
          (C.ranked.rankKey (signedKey program)) C.ranked.validRanks table z).isSome) iterations := by
  have hp := funext (predicate_output program C table captured)
  rw [hp]

end CapturedBin

end PESS.FixedPredicateExecution
