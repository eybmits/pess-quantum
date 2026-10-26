module

public import PESS.BinHybridSearch
public import PESS.TableWordPhaseResources

@[expose] public section

/-! Concrete native/read/work-space bounds for the exact bin search phase. -/

namespace PESS.BinHybridResources

open CountingBitAdditive CountingBox SortedDictionary
open BinWordPredicateResources

set_option maxHeartbeats 2500000

variable {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r) (table : Prepared C.ranked.Rank)
variable (captured : FixedPredicateExecution.CapturedDictionary program C table)

noncomputable def nativeEvents : ℕ := TableWordPhaseResources.taggedNativeEvents
  (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)

def tableReads : ℕ := TableWordPhaseResources.tableReads
  (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)

def activeBits : ℕ := TableWordPhaseResources.taggedActiveBits
  (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)

/-- Counts literal circuit events, including both complete compute/cleanup
calls and the native zero-tag phase between them. -/
theorem nativeEvents_bound : nativeEvents program C table captured ≤
    524288 * querySize program C table ^ 3 := by
  exact TableWordPhaseResources.taggedNativeEvents_polynomial
    (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)
    (querySize program C table) (querySize_pos program C table)
    (code_registers_le program C table captured) (by unfold querySize; omega)
    (BinWordPredicateResources.nativeEvents_bound program C table captured)

theorem tableReads_bound : tableReads program C table captured ≤
    104 * querySize program C table := by
  have h := TableWordPhaseResources.tableReads_bound
    (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)
  have hs := code_steps_le program C table captured
  unfold tableReads
  omega

/-- This includes all SSA words and all explicit native AIG clean work.
The literal two-bit search tag is included by the fixed tag-phase frame. -/
theorem activeBits_bound : activeBits program C table captured ≤
    32768 * querySize program C table ^ 3 := by
  exact TableWordPhaseResources.taggedActiveBits_polynomial
    (BinWordPredicate.code program C table captured).code (BinHybridSearch.selected program C table captured)
    (querySize program C table) (querySize_pos program C table)
    (code_registers_le program C table captured) (by unfold querySize; omega)
    (code_steps_le program C table captured)

end PESS.BinHybridResources
