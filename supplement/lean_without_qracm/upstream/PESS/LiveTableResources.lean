module

public import PESS.CoreResourceWidths
public import PESS.DenseAlgorithmEndToEnd
public import PESS.DenseWholeCost
public import PESS.FixedPredicateExecution
public import PESS.UnrankWordExecution
public import PESS.BinWordDecoder

@[expose] public section

/-!
# Sizes of the actual retained tables and per-trial snapshots

These bounds count explicit classical records and counter bits in the
constructors used by the algorithm. The immutable left and prime tables
are shared across repetitions. A selected bin retains one suffix table,
its fixed native decoder descriptors, and one sampled rank dictionary.
The sparse rejection trie and the literal sieve lists are included.

A snapshot bound is not a theorem about Lean's garbage collector. It is a
bound for these named structures with sequential reuse of the trial slot;
no domain-sized truth table is introduced by the model.
-/

namespace PESS.LiveTableResources

open scoped BigOperators
open PESS.CountingAutomaton PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CountingBitAdditive PESS.CountingResource PESS.PrimeHashList PESS.PrimeHashSieve
open PESS.DenseAlgorithmParameters PESS.DenseAlgorithmMixture

/-- Rank and precomputed signed-key fields of a fixed dictionary. -/
def dictionaryFields {A : Type*} (table : PESS.SortedDictionary.Prepared A)
    (keys : Vector ℤ table.data.size) : ℕ := table.data.size + keys.size

theorem dictionaryFields_eq {A : Type*} (table : PESS.SortedDictionary.Prepared A)
    (keys : Vector ℤ table.data.size) : dictionaryFields table keys = 2 * table.data.size := by
  simp [dictionaryFields, two_mul]

/-- The actual captured predicate stores one key per retained rank. -/
theorem capturedDictionary_fields {p : ℕ} [NeZero p] (program : Program) {r : ZMod p}
    (C : Certified (reduced p program) r) (table : PESS.SortedDictionary.Prepared C.ranked.Rank)
    (captured : PESS.FixedPredicateExecution.CapturedDictionary program C table) :
    dictionaryFields table captured.keys = 2 * table.data.size := dictionaryFields_eq _ _

/-- The size counter and every entry in the materialized suffix rows. -/
def counterRecords {p : ℕ} (bin : PreparedBin p) : ℕ :=
  1 + (bin.rows.map fun row => row.size).sum

theorem prepared_counterRecords {p : ℕ} [NeZero p]
    (digits : List (List (Place p))) (r : ZMod p) :
    counterRecords (prepareBin digits r) = 1 + bitLength digits * (2 * p) := by
  rw [counterRecords, prepared_rows_count]

/-- The decoder receives the same suffix rows produced by preparation. -/
def decoderCells {p : ℕ} [NeZero p] (digits : List (List (Place p))) (r : ZMod p) :
    List (Step (2 * p) × Row (2 * p)) :=
  (boxSteps digits).zip (prepareBin digits r).rows

theorem decoderCells_length {p : ℕ} [NeZero p]
    (digits : List (List (Place p))) (r : ZMod p) :
    (decoderCells digits r).length = bitLength digits := by
  simp [decoderCells, prepareBin, CountingAutomaton.compile_rows, boxSteps_length]

/-- Native lowering materializes two transition arrays and one count array
per input bit, each with an explicit rejecting row. -/
theorem native_decoder_records {p w n : ℕ} [NeZero p]
    (digits : List (List (Place p))) (r : ZMod p) (state rank : Fin n) :
    (PESS.UnrankWordExecution.build (w := w) (decoderCells digits r) state rank).code.capturedRecords =
      3 * bitLength digits * (2 * p + 1) := by
  rw [PESS.UnrankWordExecution.build_capturedRecords, decoderCells_length]

/-- The literal candidate pairs, marks, two flag arrays, scan indices,
scanned prime list, and final retained prime vector. This deliberately
allows constructor phases to overlap, giving a common safe envelope. -/
def sieveRecords (j : ℕ) : ℕ :=
  2 * (candidates (rangeExponent j)).length +
    (PESS.PrimeHashCost.markWithCost (rangeExponent j) (candidates (rangeExponent j))).1.length +
    2 * (primeRange j + 1) + (List.finRange (primeRange j + 1)).length +
    (sievedPrimes (rangeExponent j)).length + (primeTable j).size

theorem prime_vector_le_range (j : ℕ) : (primeTable j).size ≤ primeRange j := by
  change 2 ^ j ≤ 2 ^ rangeExponent j
  exact Nat.pow_le_pow_right (by decide) (by unfold rangeExponent; omega)

theorem sieveRecords_bound (j : ℕ) : sieveRecords j ≤ (6 * rangeExponent j + 9) * primeRange j := by
  have hc := candidates_length_le (rangeExponent j)
  have hm : (PESS.PrimeHashCost.markWithCost (rangeExponent j) (candidates (rangeExponent j))).1.length ≤
      (candidates (rangeExponent j)).length := by
    rw [PESS.PrimeHashCost.mark_output, List.length_map]
    exact List.length_filter_le _ _
  have hp : (sievedPrimes (rangeExponent j)).length ≤ primeRange j + 1 := by
    unfold sievedPrimes
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hv := prime_vector_le_range j
  have hpos : 1 ≤ primeRange j := Nat.one_le_pow _ _ (by decide)
  change (candidates (rangeExponent j)).length ≤ 2 * rangeExponent j * primeRange j at hc
  unfold sieveRecords
  rw [List.length_finRange]
  nlinarith only [hc, hm, hp, hv, hpos]

private theorem generated_rangeExponent (S L ell : ℕ) (hS : 0 < S) (hSpow : S ≤ 2 ^ ell) :
    rangeExponent (listExponent (S * L)) ≤ 2 * PESS.DenseAlgorithmParameters.width ell L := by
  have hj := prime_exponent_le S L ell hS hSpow
  have hs := PESS.PrimeHashList.size_le_self (listExponent (S * L) + 1)
  unfold rangeExponent PESS.DenseAlgorithmParameters.width
  omega

private theorem cubic_envelope (S W K P : ℕ) (hW : 1 ≤ W)
    (hK : K ≤ 2 * W) (hP : P ≤ 64 * S * W ^ 2) :
    (6 * K + 9) * P ≤ 1344 * S * W ^ 3 := by
  have hf : 6 * K + 9 ≤ 21 * W := by omega
  calc
    _ ≤ (21 * W) * (64 * S * W ^ 2) := Nat.mul_le_mul hf hP
    _ = _ := by ring

theorem generated_sieveRecords (S L ell : ℕ) (hS : 0 < S)
    (hL : 0 < L) (hSpow : S ≤ 2 ^ ell) :
    sieveRecords (listExponent (S * L)) ≤ 1344 * S * PESS.DenseAlgorithmParameters.width ell L ^ 3 := by
  exact (sieveRecords_bound _).trans
    (cubic_envelope _ _ _ _ (by unfold PESS.DenseAlgorithmParameters.width; omega)
      (generated_rangeExponent S L ell hS hSpow)
      (generated_range_le S L ell hS hL hSpow))

/-- Exactly the selected list, its sparse trie, and the sorted dictionary's
rank/key fields. The universe of possible ranks is never materialized. -/
def sampleFields {w : ℕ} (key : PESS.DenseAlgorithmSampleExecution.Rank w → ℤ)
    (s : PESS.DenseAlgorithmSampleExecution.State w) : ℕ :=
  s.chosen.length + PESS.DenseAlgorithmTrie.nodes s.tree +
    2 * (PESS.DenseAlgorithmBinTrace.prepareRanks key s.chosen).1.data.size

theorem sampled_fields {w k : ℕ} (key : PESS.DenseAlgorithmSampleExecution.Rank w → ℤ)
    (b cap : ℕ)
    (tape : PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmSampleExecution.Rank w) cap) k)
    (s : PESS.DenseAlgorithmSampleExecution.State w)
    (hs : (PESS.DenseAlgorithmSampleExecution.runWithCost b cap tape).1 = some s) :
    sampleFields key s ≤ k * (w + 4) := by
  have hn := PESS.DenseAlgorithmSampleExecution.run_nodes b cap tape s hs
  have hl := (PESS.DenseAlgorithmSampleExecution.run_state_spec b cap tape s hs).1
  unfold sampleFields
  rw [PESS.DenseAlgorithmBinTrace.prepareRanks_size, hl]
  nlinarith only [hn]

/-- This bound also applies to every prefix state of the capped sampler. -/
theorem generated_sampleFields {w k : ℕ} (key : PESS.DenseAlgorithmSampleExecution.Rank w → ℤ)
    (b cap : ℕ)
    (tape : PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmSampleExecution.Rank w) cap) k)
    (s : PESS.DenseAlgorithmSampleExecution.State w)
    (hs : (PESS.DenseAlgorithmSampleExecution.runWithCost b cap tape).1 = some s)
    (S L ell : ℕ) (hS : 0 < S) (hL : 0 < L) (hSpow : S ≤ 2 ^ ell)
    (hw : w ≤ ell + 1) (hk : k ≤ sampleSize (listExponent (S * L))) :
    sampleFields key s ≤ 131072 * S * PESS.DenseAlgorithmParameters.width ell L ^ 3 := by
  have hc := hk.trans (generated_samples_le S L ell hS hL hSpow)
  have hw' : w + 4 ≤ 2 * PESS.DenseAlgorithmParameters.width ell L := by unfold PESS.DenseAlgorithmParameters.width; omega
  calc
    _ ≤ k * (w + 4) := sampled_fields key b cap tape s hs
    _ ≤ (65536 * S * PESS.DenseAlgorithmParameters.width ell L ^ 2) * (2 * PESS.DenseAlgorithmParameters.width ell L) := Nat.mul_le_mul hc hw'
    _ = _ := by ring

/-- The literal compact left constructor has at most S records, for all
keys and both full and boundary-digit split shapes. -/
theorem chosen_left_records {m : ℕ} (d : Fin m → ℕ) (hd : ∀i, 1 ≤ d i)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < PESS.StabilityProfile.boxPopulation d)
    (key : PESS.CarryCore.LowDigits d
      (PESS.CompactBoxSplit.choose d hd S hS hSN).index
      (PESS.CompactBoxSplit.choose d hd S hS hSN).lowSize → ℤ) :
    (PESS.SortedDictionary.prepare key (PESS.CompactBoxSplit.leftInputs d
      (PESS.CompactBoxSplit.choose d hd S hS hSN).index
      (PESS.CompactBoxSplit.choose d hd S hS hSN).lowSize)).data.size ≤ S := by
  rw [PESS.SortedDictionary.prepare_size]
  exact (PESS.CompactBoxSplit.chosen_sizes d hd S hS hSN).1


/-- The complete native decoder also retains its terminal acceptance table. -/
theorem complete_decoder_records {p : ℕ} [NeZero p]
    (digits : List (List (Place p))) (r : ZMod p) :
    (PESS.BinWordDecoder.code (prepareBin digits r)).code.capturedRecords =
      (3 * bitLength digits + 1) * (2 * p + 1) :=
  PESS.BinWordDecoder.code_capturedRecords (prepareCertified digits r)

/-- Actual suffix counters plus all captured tables of the complete native decoder. -/
def selectedFields {p : ℕ} [NeZero p] (program : Program) (r : ZMod p) : ℕ :=
  counterRecords (prepareBin (reduced p program) r) +
    (PESS.BinWordDecoder.code (prepareBin (reduced p program) r)).code.capturedRecords

private theorem selected_envelope (S W ell p : ℕ) (hS : 1 ≤ S) (hW : 1 ≤ W)
    (hell : ell ≤ W) (hp : p ≤ 64 * S * W ^ 2) :
    2 + 8 * ell * p + 3 * ell + 2 * p ≤ 1024 * S * W ^ 3 := by
  have hm : ell * p ≤ 64 * S * W ^ 3 := by
    calc
      _ ≤ W * (64 * S * W ^ 2) := Nat.mul_le_mul hell hp
      _ = _ := by ring
  have hw3 : W ≤ W ^ 3 := Nat.le_self_pow (by decide) W
  have hs3 : W ^ 3 ≤ S * W ^ 3 := by simpa using Nat.mul_le_mul_right (W ^ 3) hS
  have he : ell ≤ S * W ^ 3 := hell.trans (hw3.trans hs3)
  have hone : 1 ≤ S * W ^ 3 := hW.trans (hw3.trans hs3)
  have hw23 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW (by decide)
  have hp3 : p ≤ 64 * S * W ^ 3 := hp.trans (Nat.mul_le_mul_left (64 * S) hw23)
  nlinarith only [hm, he, hone, hp3]

theorem generated_selectedFields {p : ℕ} [NeZero p] (program : Program) (r : ZMod p)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S ≤ Fintype.card (InputBox program)) (hp : p ≤ primeRange (primeExponent program S)) :
    selectedFields program r ≤
      1024 * S * PESS.DenseWholeCost.inputWidth program ^ 3 := by
  have hSpow := hSM.trans (program_population_le program)
  have hL : 0 < keyBits program := by unfold keyBits; omega
  have hr := generated_range_le S (keyBits program) (programBits program) (by omega) hL hSpow
  have hp' : p ≤ 64 * S * PESS.DenseWholeCost.inputWidth program ^ 2 := hp.trans hr
  have he : selectedFields program r =
      2 + 8 * programBits program * p + 3 * programBits program + 2 * p := by
    simp only [selectedFields, prepared_counterRecords, complete_decoder_records,
      PESS.CountingRankerCost.reduced_bitLength]
    ring
  rw [he]
  apply selected_envelope _ _ _ _ hS
  · exact (PESS.DenseWholeCost.width_ge program).trans' (by decide)
  · unfold PESS.DenseWholeCost.inputWidth PESS.DenseAlgorithmParameters.width
    omega
  · exact hp'

/-- Actual stored natural counters have polynomial bit width as well as a
linear-in-S record bound. -/
theorem generated_counterBits {p : ℕ} [NeZero p] (program : Program) (r : ZMod p)
    (S : ℕ) (hS : 1 ≤ S) (hSM : S ≤ Fintype.card (InputBox program))
    (hp : p ≤ primeRange (primeExponent program S)) :
    counterBits (prepareBin (reduced p program) r) ≤
      2048 * S * PESS.DenseWholeCost.inputWidth program ^ 4 := by
  let W := PESS.DenseWholeCost.inputWidth program
  have hF := generated_selectedFields program r S hS hSM hp
  have hrec : programBits program * (2 * p) + 1 ≤ 1024 * S * W ^ 3 := by
    have hle : counterRecords (prepareBin (reduced p program) r) ≤
        selectedFields program r := Nat.le_add_right _ _
    rw [prepared_counterRecords, PESS.CountingRankerCost.reduced_bitLength] at hle
    simpa only [Nat.add_comm] using hle.trans hF
  have hw : programBits program + 1 ≤ 2 * W := by
    unfold W PESS.DenseWholeCost.inputWidth PESS.DenseAlgorithmParameters.width
    omega
  have hb := prepared_counter_bits (reduced p program) r
  rw [PESS.CountingRankerCost.reduced_bitLength] at hb
  calc
    _ ≤ (programBits program * (2 * p) + 1) * (programBits program + 1) := hb
    _ ≤ (1024 * S * W ^ 3) * (2 * W) := Nat.mul_le_mul hrec hw
    _ = _ := by ring

/-- The exact compact dictionary constructor used at the start of dense run. -/
def leftFields (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) : ℕ :=
  let c := PESS.CountingBitSplit.choice program S hS hSN
  let D := PESS.CountingBitSplit.chosenSplit program S hS hSN
  let xs := PESS.CompactBoxSplit.leftInputs (PESS.CountingBitSplit.radix program) c.index c.lowSize
  2 * (PESS.DenseAlgorithmDictionaryCost.prepareWithCost (fun l => D.leftKey l) xs).1.data.size

theorem leftFields_bound (program : Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) : leftFields program S hS hSN ≤ 2 * S := by
  unfold leftFields
  dsimp only
  rw [PESS.DenseAlgorithmDictionaryCost.prepare_output, PESS.SortedDictionary.prepare_size]
  apply Nat.mul_le_mul_left
  exact (PESS.CompactBoxSplit.chosen_sizes (PESS.CountingBitSplit.radix program)
    (PESS.CountingBitSplit.radix_positive program) S hS
    (by simpa only [PESS.CountingBitSplit.population_eq_card] using hSN)).1

/-- A common envelope for all fixed classical structures in a selected
trial, including the constructor's temporary sieve data. Each trial uses
one such slot; its repeated count is not a multiplicative storage factor. -/
def denseSnapshotFields {p w : ℕ} [NeZero p] (program : Program) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (InputBox program))
    (r : ZMod p)
    (key : PESS.DenseAlgorithmSampleExecution.Rank w → ℤ)
    (sample : PESS.DenseAlgorithmSampleExecution.State w) : ℕ :=
  leftFields program S hS hSN + (primeTable (primeExponent program S)).size +
    selectedFields program r + sampleFields key sample +
    sieveRecords (primeExponent program S)

/-- Every actual successful sample, including each prefix reached while
sampling, obeys one O(S·inputWidth³) classical-record envelope. -/
theorem generated_denseSnapshotFields {p w k : ℕ} [NeZero p]
    (program : Program) (S : ℕ) (hS : 1 ≤ S) (hSN : S < Fintype.card (InputBox program))
    (r : ZMod p)
    (key : PESS.DenseAlgorithmSampleExecution.Rank w → ℤ) (b cap : ℕ)
    (tape : PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmSampleExecution.Rank w) cap) k)
    (sample : PESS.DenseAlgorithmSampleExecution.State w)
    (hsample : (PESS.DenseAlgorithmSampleExecution.runWithCost b cap tape).1 = some sample)
    (hp : p ≤ primeRange (primeExponent program S))
    (hw : w ≤ programBits program + 1) (hk : k ≤ sampleSize (primeExponent program S)) :
    denseSnapshotFields program S hS hSN r key sample ≤
      262144 * S * PESS.DenseWholeCost.inputWidth program ^ 3 := by
  let W := PESS.DenseWholeCost.inputWidth program
  have hSpow := hSN.le.trans (program_population_le program)
  have hL : 0 < keyBits program := by unfold keyBits; omega
  have hleft := leftFields_bound program S hS hSN
  have hprime := (prime_vector_le_range (primeExponent program S)).trans
    (generated_range_le S (keyBits program) (programBits program) (by omega) hL hSpow)
  have hselected := generated_selectedFields program r S hS hSN.le hp
  have hsample' := generated_sampleFields key b cap tape sample hsample S (keyBits program)
    (programBits program) (by omega) hL hSpow hw hk
  have hsieve := generated_sieveRecords S (keyBits program) (programBits program) (by omega) hL hSpow
  have hW : 1 ≤ W := (PESS.DenseWholeCost.width_ge program).trans' (by decide)
  have hW2 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW (by decide)
  have hW3 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ hW
  have hp' : (primeTable (primeExponent program S)).size ≤ 64 * S * W ^ 3 :=
    hprime.trans (Nat.mul_le_mul_left (64 * S) hW2)
  have hl' : leftFields program S hS hSN ≤ 2 * S * W ^ 3 :=
    hleft.trans (by simpa using Nat.mul_le_mul_left (2 * S) hW3)
  change selectedFields program r ≤ 1024 * S * W ^ 3 at hselected
  change sampleFields key sample ≤ 131072 * S * W ^ 3 at hsample'
  change sieveRecords (primeExponent program S) ≤ 1344 * S * W ^ 3 at hsieve
  unfold denseSnapshotFields
  change _ ≤ 262144 * S * W ^ 3
  nlinarith only [hp', hl', hselected, hsample', hsieve]


/-- The common dense record envelope is polynomial in the original integer
input encoding for every member of the actual ordered core family. -/
theorem ordered_family_memory_cap {m : ℕ} (d a : Fin m → ℕ)
    (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : PESS.StabilityFourier.boxSpan d a + 1 < PESS.StabilityProfile.boxPopulation d)
    (tag : PESS.CoreFamilyUniform.Tag (PESS.StabilityReductions.familyPlan d a hd ha hpess).val)
    (S : ℕ) :
    let D := PESS.CoreProductEncoding.familyDescription (PESS.StabilityReductions.orderedD d a)
      (PESS.StabilityReductions.orderedA d a)
      (fun i => le_trans (by decide) (hd (PESS.StabilityOrdering.ordering d a i)))
      (PESS.StabilityReductions.familyPlan d a hd ha hpess).val tag
    let program := PESS.CountingOrdinaryBridge.descriptionProgram D
    262144 * S * PESS.DenseWholeCost.inputWidth program ^ 3 ≤
      262144 * S * (PESS.MainResourceBounds.inputBits d a + 10) ^ 6 := by
  dsimp only
  have h := PESS.CoreResourceWidths.ordered_family_inputWidth d a hd ha hpess tag
  have hs := Nat.mul_le_mul_left (262144 * S) (Nat.pow_le_pow_left h 3)
  simpa only [PESS.DenseWholeCost.inputWidth, ← pow_mul] using hs

end PESS.LiveTableResources
