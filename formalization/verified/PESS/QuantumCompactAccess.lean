module

public import PESS.CompactDictionary

@[expose] public section

/-!
# An explicitly captured compact dictionary

The ready table is a value passed to every query. A query performs the
verified binary search and partial decode, and returns its actual probe
counter. It contains no call to sorting or table construction. This is
the fixed-read continuation used by the compact quantum predicates.
-/

namespace PESS.QuantumCompactAccess

open CompactDictionary

variable {X L R K : Type*} [AddGroup K]
variable (D : Split X L R K) (code : K → ℤ)

structure QueryResult (X : Type*) where
  value : Option X
  probes : ℕ

/-- Read the already materialized array, retaining the actual binary-search counter. -/
def query (table : SortedDictionary.Prepared L) (target : K) (r : R) : QueryResult X :=
  let found := FixedLookup.lookup (SortedDictionary.tableKey (fun l => code (D.leftKey l)) table)
    (code (target - D.rightKey r))
  ⟨(found.index.map (fun i => table.data[i])).bind (fun l => D.decode (l, r)), found.probes⟩

theorem query_probes (table : SortedDictionary.Prepared L) (target : K) (r : R) :
    (query D code table target r).probes ≤ table.data.size.log2 + 1 :=
  FixedLookup.lookup_probe_bound _ _

/-- The captured implementation has exactly the previous recovery semantics. -/
theorem query_prepared (leftInputs : List L) (target : K) (r : R) :
    (query D code (prepared D code leftInputs) target r).value =
      recover D code leftInputs target r := rfl

/-- A literal continuation over the same array; construction is not repeated by the loop. -/
def runQueries (table : SortedDictionary.Prepared L) (requests : List (K × R)) :
    List (QueryResult X) := requests.map (fun tr => query D code table tr.1 tr.2)

theorem runQueries_probes (table : SortedDictionary.Prepared L) (requests : List (K × R)) :
    ((runQueries D code table requests).map QueryResult.probes).sum ≤
      requests.length * (table.data.size.log2 + 1) := by
  induction requests with
  | nil => simp [runQueries]
  | cons tr rest ih =>
    simp only [runQueries, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have h := query_probes D code table tr.1 tr.2
    nlinarith

/-- The only construction in this actual request batch occurs before the continuation. -/
def prepareAndRun (leftInputs : List L) (requests : List (K × R)) : List (QueryResult X) :=
  let table := prepared D code leftInputs
  runQueries D code table requests

theorem prepareAndRun_probes (leftInputs : List L) (requests : List (K × R)) :
    ((prepareAndRun D code leftInputs requests).map QueryResult.probes).sum ≤
      requests.length * (leftInputs.length.log2 + 1) := by
  simpa only [prepareAndRun, prepared, SortedDictionary.prepare_size] using
    runQueries_probes D code (prepared D code leftInputs) requests

end PESS.QuantumCompactAccess
