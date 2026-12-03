module
public import PESS.DenseAlgorithmRanked
public import PESS.DenseAlgorithmSampleExecution

@[expose] public section

/-!
# Literal numerical-rank predicates against captured dictionaries

The proof-domain `validRanks` is never built by this oracle. Membership is
one integer bound test. The sorted sample table is an input value, so the
query cannot trigger either sample sorting or bin-table construction.
-/

namespace PESS.DenseAlgorithmRankOracle

open PESS.DenseAlgorithmRanked PESS.DenseAlgorithmBin PESS.SortedDictionary

variable {X : Type*} {domain : Finset X} (D : Ranked domain)

/-- The efficient predicate/recovery used by the physical search oracle. -/
def recover (key : X → ℤ) (table : Prepared D.Rank) (r : D.Rank) : Option (D.Rank × D.Rank) :=
  if r.val < D.size then
    (lookup (D.rankKey key) table (D.rankKey key r)).bind
      (fun t => if r = t then none else some (r, t))
  else none

/-- Exact pointwise equality with the bin-law predicate; no domain enumeration is needed. -/
theorem recover_refines (key : X → ℤ) (table : Prepared D.Rank) (r : D.Rank) :
    recover D key table r = recoverPrepared (D.rankKey key) D.validRanks table r := by
  simp [recover, recoverPrepared, Ranked.validRanks]

/-- A captured-table query returns its exact result and actual binary-search probe count. -/
def recoverWithProbes (key : X → ℤ) (table : Prepared D.Rank) (r : D.Rank) :
    Option (D.Rank × D.Rank) × ℕ :=
  if r.val < D.size then
    let v := PESS.FixedLookup.lookup (tableKey (D.rankKey key) table) (D.rankKey key r)
    let result := (v.index.map (fun i => table.data[i])).bind
      (fun t => if r = t then none else some (r, t))
    (result, v.probes)
  else (none, 0)

theorem recoverWithProbes_output (key : X → ℤ) (table : Prepared D.Rank) (r : D.Rank) :
    (recoverWithProbes D key table r).1 = recover D key table r := by
  by_cases hr : r.val < D.size <;> simp [recoverWithProbes, recover, lookup, hr]

theorem recoverWithProbes_bound (key : X → ℤ) (table : Prepared D.Rank) (r : D.Rank) :
    (recoverWithProbes D key table r).2 ≤ table.data.size.log2 + 1 := by
  unfold recoverWithProbes
  split_ifs
  · exact PESS.FixedLookup.lookup_probe_bound _ _
  · simp

theorem prepared_recover_probe_bound (key : X → ℤ) (sample : List D.Rank) (r : D.Rank) :
    (recoverWithProbes D key (prepare (D.rankKey key) sample) r).2 ≤ sample.length.log2 + 1 := by
  simpa only [prepare_size] using recoverWithProbes_bound D key (prepare (D.rankKey key) sample) r

end PESS.DenseAlgorithmRankOracle
