module

public import PESS.CompactHybridSearch
public import PESS.CompactWordPredicateResources
public import PESS.TableWordPhaseResources

@[expose] public section

/-! Actual complete compact hybrid phase event, read, and clean-work counters. -/

namespace PESS.CompactHybridResources

open CarryCore CompactBoxSplit CompactWordPredicateResources

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
variable [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)
variable (excluded : Option (Right d i h))

noncomputable def nativeEvents : ℕ := TableWordPhaseResources.nativeEvents
  (CompactWordPredicate.code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).code
  (CompactHybridPhase.selected d a i h table target excluded)

def tableReads : ℕ := TableWordPhaseResources.tableReads
  (CompactWordPredicate.code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).code
  (CompactHybridPhase.selected d a i h table target excluded)

def activeBits : ℕ := TableWordPhaseResources.activeBits
  (CompactWordPredicate.code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).code
  (CompactHybridPhase.selected d a i h table target excluded)

theorem nativeEvents_bound : nativeEvents d a i h table target excluded ≤
    524288 * querySize (q := q) d i h table ^ 3 := by
  apply TableWordPhaseResources.nativeEvents_polynomial
  · exact querySize_pos d i h table
  · exact code_registers_le d a i h table target _
  · unfold querySize
    omega
  · exact CompactWordPredicateResources.nativeEvents_bound d a i h table target _

theorem tableReads_bound : tableReads d a i h table target excluded ≤
    104 * querySize (q := q) d i h table := by
  apply TableWordPhaseResources.tableReads_polynomial
  exact code_steps_le d a i h table target _

theorem activeBits_bound : activeBits d a i h table target excluded ≤
    32768 * querySize (q := q) d i h table ^ 3 := by
  apply TableWordPhaseResources.activeBits_polynomial
  · exact querySize_pos d i h table
  · exact code_registers_le d a i h table target _
  · unfold querySize
    omega
  · exact code_steps_le d a i h table target _

end PESS.CompactHybridResources
