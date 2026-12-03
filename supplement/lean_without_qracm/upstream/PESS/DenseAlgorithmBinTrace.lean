module
public import PESS.DenseAlgorithmDictionaryCost
public import PESS.DenseAlgorithmSampleExecution
public import PESS.SearchTrace

@[expose] public section

/-!
# Executed classical branches and dense-bin operation traces

The stages below actually run the costed rank sort and costed key dictionary
constructor. Their output law is the previously proved bin continuation.
A trace records these returned counters and the sampled quantum iteration
index. Table probes inside a marked check are separately bounded by the
proved fixed-dictionary binary search; key evaluation is a decoder macro
whose word/bit implementation is refined by the counting modules.
-/

namespace PESS.DenseAlgorithmBinTrace

open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.SortedDictionary PESS.SortCost
open PESS.DenseAlgorithmBin PESS.DenseAlgorithmSampleExecution PESS.DenseAlgorithmDictionaryCost

variable {w : ℕ}

/-- A rank sort precedes key sorting, giving exactly the canonical set order. -/
def prepareRanks (key : Rank w → ℤ) (xs : List (Rank w)) : Prepared (Rank w) × ℕ :=
  let ranks := sortWithCost (fun a b => decide (a ≤ b)) xs
  let table := PESS.DenseAlgorithmDictionaryCost.prepareWithCost key ranks.1
  (table.1, ranks.2 + table.2)

theorem sorted_toFinset (xs : List (Rank w)) (hn : xs.Nodup) :
    (sortWithCost (fun a b => decide (a ≤ b)) xs).1 = xs.toFinset.sort (· ≤ ·) := by
  rw [sort_output]
  have hp := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
  have hnd := hp.nodup_iff.mpr hn
  have hpair := List.pairwise_mergeSort
    (le := fun a b : Rank w => decide (a ≤ b))
    (fun a b c hab hbc => by simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    (fun a b => by simpa using le_total a b) xs
  have heq := (List.toFinset_sort (r := (· ≤ ·)) hnd).mpr (by simpa using hpair)
  have hf : (xs.mergeSort (fun a b => decide (a ≤ b))).toFinset = xs.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact hp.mem_iff
  rw [hf] at heq
  exact heq.symm

theorem prepareRanks_output (key : Rank w → ℤ) (xs : List (Rank w)) (hn : xs.Nodup) :
    (prepareRanks key xs).1 = prepareSample key xs.toFinset := by
  simp only [prepareRanks, PESS.DenseAlgorithmDictionaryCost.prepare_output,
    sorted_toFinset xs hn, prepareSample]

theorem prepareRanks_size (key : Rank w → ℤ) (xs : List (Rank w)) :
    (prepareRanks key xs).1.data.size = xs.length := by
  simp only [prepareRanks, PESS.DenseAlgorithmDictionaryCost.prepare_output, prepare_size, sort_length]

theorem prepareRanks_work (key : Rank w → ℤ) (xs : List (Rank w)) :
    (prepareRanks key xs).2 ≤ 12 * (xs.length.log2 + 1) * xs.length := by
  have hr := sort_work_bound (fun a b => decide (a ≤ b)) xs
  have ht := PESS.DenseAlgorithmDictionaryCost.prepare_work key
    (sortWithCost (fun a b => decide (a ≤ b)) xs).1
  simp only [sort_length] at ht
  dsimp only [prepareRanks]
  nlinarith

/-- This predicate uses a numerical comparison rather than a finite-set traversal. -/
def recoverBound (key : Rank w → ℤ) (b : ℕ) (table : Prepared (Rank w)) (r : Rank w) :
    Option (Rank w × Rank w) :=
  if r.val < b then (lookup key table (key r)).bind
    (fun t => if r = t then none else some (r, t)) else none

theorem recoverBound_refines (key : Rank w → ℤ) (b : ℕ) (table : Prepared (Rank w)) (r : Rank w) :
    recoverBound key b table r = recoverPrepared key (domain w b) table r := by
  simp [recoverBound, recoverPrepared, domain]

/-- Actual fixed-table continuation, including early return on an adjacent collision. -/
noncomputable def afterListLaw (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (Q : ℕ) :
    Law (Option (Rank w × Rank w)) :=
  let table := (prepareRanks key xs).1
  match table.collision with
  | some pair => pureLaw (some pair)
  | none => mapLaw (searchLaw (fun r => (recoverBound key b table r).isSome) Q)
      (fun o => o.bind (recoverBound key b table))

/-- The instrumented constructor has exactly the old verified algorithm's result law. -/
theorem afterListLaw_refines (key : Rank w → ℤ) (b : ℕ) (xs : List (Rank w)) (hn : xs.Nodup)
    (B num den : ℕ) :
    afterListLaw key b xs (PESS.SearchBudget.rationalCap B num den) =
      afterSample key (domain w b) xs.toFinset B num den := by
  dsimp only [afterListLaw, afterSample]
  rw [prepareRanks_output key xs hn]
  have he : recoverBound key b (prepareSample key xs.toFinset) =
      recoverPrepared key (domain w b) (prepareSample key xs.toFinset) := by
    funext r
    exact recoverBound_refines key b _ r
  rw [he]
  cases hc : (prepareSample key xs.toFinset).collision with
  | none =>
      apply PESS.DenseAlgorithmTape.law_eq_of_expect
      intro f
      simp only [PESS.DenseAlgorithmLaw.map_expect]
  | some pair =>
      apply PESS.DenseAlgorithmTape.law_eq_of_expect
      intro f
      simp only [pure_expect]

/-- The trace exposes every expensive stage; a search ticket is its actual iteration draw. -/
inductive Event where
  | classical (operations : ℕ)
  | quantumSearch (iterations maximumProbes : ℕ)
  deriving DecidableEq

/-- A counter of word-level macros. A marked check and its inverse use at most
one dictionary path each; numerical bit costs multiply this count later. -/
def Event.count : Event → ℕ
  | .classical n => n
  | .quantumSearch i p => (2 * i + 1) * (p + 1)

def traceCount (trace : List Event) : ℕ := (trace.map Event.count).sum

def afterListTrace (key : Rank w → ℤ) (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q) : List Event :=
  let table := prepareRanks key xs
  match table.1.collision with
  | some _ => [.classical table.2]
  | none => [.classical table.2, .quantumSearch ticket.val (table.1.data.size.log2 + 1)]

/-- Every actual continuation trace obeys the same cap, regardless of its success. -/
theorem afterListTrace_bound (key : Rank w → ℤ) (xs : List (Rank w)) (Q : ℕ) (ticket : Fin Q) :
    traceCount (afterListTrace key xs Q ticket) ≤
      12 * (xs.length.log2 + 1) * xs.length + (2 * Q + 1) * (xs.length.log2 + 2) := by
  have ht := prepareRanks_work key xs
  have hs := prepareRanks_size key xs
  have hq := ticket.isLt
  dsimp only [afterListTrace]
  cases hc : (prepareRanks key xs).1.collision with
  | none =>
    simp only [traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero, hs]
    nlinarith
  | some pair =>
      simp only [traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero]
      nlinarith

/-- A complete sampled path runs the cached sampler before its actual table/search continuation. -/
def sampledTrace (key : Rank w → ℤ) (b cap k Q : ℕ)
    (tape : PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmTape.Tape (Rank w) cap) k)
    (ticket : Fin Q) : List Event :=
  let sample := runWithCost b cap tape
  match sample.1 with
  | none => [.classical sample.2]
  | some s => .classical sample.2 :: afterListTrace key s.chosen Q ticket

theorem sampledTrace_bound (key : Rank w → ℤ) (b cap k Q : ℕ)
    (tape : PESS.DenseAlgorithmTape.Tape (PESS.DenseAlgorithmTape.Tape (Rank w) cap) k)
    (ticket : Fin Q) :
    traceCount (sampledTrace key b cap k Q tape ticket) ≤
      k * stepBudget w cap + 1 + 12 * (k.log2 + 1) * k + (2 * Q + 1) * (k.log2 + 2) := by
  have hr := run_work b cap tape
  dsimp only [sampledTrace]
  cases hs : (runWithCost b cap tape).1 with
  | none =>
      simp only [traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero]
      nlinarith
  | some s =>
      have hn := (run_state_spec b cap tape s hs).1
      have ht := afterListTrace_bound key s.chosen Q ticket
      rw [hn] at ht
      change (runWithCost b cap tape).2 + traceCount (afterListTrace key s.chosen Q ticket) ≤ _
      nlinarith

end PESS.DenseAlgorithmBinTrace
