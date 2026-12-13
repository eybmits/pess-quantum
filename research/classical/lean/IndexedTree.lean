import ListBuild
import FilterCost

/-! The instantiated, list-based search and its relationship to the
analytical tree. This implementation need not use the same order within
a bucket as the finite-set specification. -/
namespace PESS.ClassicalTree.Execution.Index
variable {t u : ℕ} (P : Input t u) (n C : ℕ)

def runList : ListBatch (Block t u 4) :=
  execute P n C (fun k x => (checkPass k x).data)

def outputList := (runList P n C).result.getD []

theorem runList_ok (h : KeyBounds P n) :
    Refines (charge n t u) (runList P n C) (run P C) :=
  execute_ok P n C _ h checkPass_data

theorem outputList_nodup (h : KeyBounds P n) : (outputList P n C).Nodup := by
  unfold outputList
  cases e : (runList P n C).result with
  | none => exact List.nodup_nil
  | some xs => exact (runList_ok P n C h).1 xs e

private theorem refines_out {X : Type} [DecidableEq X] {D : ℕ} {l : ListBatch X} {s : Batch X}
    (h : Refines D l s) :
    (l.result.getD []).toFinset = s.result.getD ∅ := by
  rw [← h.2.1]
  cases l.result <;> ext x <;> simp only [Option.getD_some,Option.getD_none,Option.map_some,
    Option.map_none,List.mem_toFinset,List.not_mem_nil,Finset.notMem_empty]

open Classical

theorem outputList_correct (h : KeyBounds P n) :
    (outputList P n C).toFinset = output P C :=
  refines_out (runList_ok P n C h)

theorem runList_steps (h : KeyBounds P n) :
    (runList P n C).steps + 1 ≤ charge n t u * (run P C).visits :=
  (runList_ok P n C h).2.2

theorem outputList_length (h : KeyBounds P n) :
    (outputList P n C).length = (output P C).card := by
  rw [← List.toFinset_card_of_nodup (outputList_nodup P n C h), outputList_correct P n C h]

end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.runList_ok
#print axioms PESS.ClassicalTree.Execution.Index.outputList_nodup
#print axioms PESS.ClassicalTree.Execution.Index.outputList_correct
#print axioms PESS.ClassicalTree.Execution.Index.runList_steps
#print axioms PESS.ClassicalTree.Execution.Index.outputList_length
