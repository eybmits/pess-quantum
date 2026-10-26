module

public import PESS.HybridSequential
public import PESS.CompactHybridResources
public import PESS.SequentialPairLaw

@[expose] public section

/-!
# Compact witness searches with actual tickets and separate resource counters

Each history contains the selected amplification ticket and the resulting
measurement. The second search is executed only after a successful first
search, and excludes its measured rank. The predicate, native diffusion,
validation program and fixed-table reads are the concrete implementations.
The final witness map has its own classical recovery refinement.
-/

namespace PESS.CompactSearchExecution

open scoped BigOperators
open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw QuantumAmplification
open SearchExecution CompactWordPredicateResources
open HybridExecution

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
variable (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

def ticketBits (X : Type*) [Fintype X] : ℕ := Nat.log2 (16 * (Nat.sqrt (Fintype.card X) + 1))

noncomputable def ticketLaw (X : Type*) [Fintype X] : Law (Fin (searchCap X)) :=
  letI : NeZero (searchCap X) := ⟨by unfold searchCap QuantumExcessExecution.naturalIterationCap; positivity⟩
  PrimeHash.uniformLaw _

theorem ticketLaw_fairBits (X : Type*) [Fintype X] :
    ticketLaw X = SearchTrace.fairBitsLaw (ticketBits X) := by
  rw [SearchTrace.fairBitsLaw_uniform]
  rfl

noncomputable def lawAt (excluded : Option (Right d i h)) (j : ℕ) : Law (Option (Right d i h)) :=
  TableWordSearch.searchLaw (CompactHybridPhase.phase d a i h table target excluded)
    (CompactRightRank.rank d i h) (CompactWordSearch.domainPredicate d a i h hh table target excluded)
    (CompactHybridPhase.phase_correct d a i h table target hd hh excluded) j

theorem lawAt_eq (excluded : Option (Right d i h)) (j : ℕ) :
    lawAt d a hd i h hh table target excluded j =
      SearchTrace.searchLawAt (CompactWordSearch.domainPredicate d a i h hh table target excluded) j :=
  TableWordSearch.searchLaw_eq _ _ _ _ _

noncomputable def queryUsage (excluded : Option (Right d i h)) (j : ℕ) : Usage :=
  let code := (CompactWordPredicate.code d a i h table target
    (CompactWordSearch.excludedRanks d i h excluded)).code
  { classicalOps := ticketBits (Right d i h) + NativeSearchReflection.bits (Right d i h) + code.steps
    nativeEvents := ticketBits (Right d i h) + NativeSearchReflection.bits (Right d i h) +
      j * (NativeSearchReflection.reflectionEvents (Right d i h) +
        CompactHybridResources.nativeEvents d a i h table target excluded)
    tableReads := (TableWordProgram.compile code).tableReads +
      j * CompactHybridResources.tableReads d a i h table target excluded
    activeBits := max (ticketBits (Right d i h))
      (max (NativeSearchReflection.activeBits (Right d i h))
        (CompactHybridResources.activeBits d a i h table target excluded))
    retainedRecords := 2 * code.capturedRecords + table.data.size + 2 * m }

noncomputable def search (excluded : Option (Right d i h)) : Execution (Option (Right d i h)) :=
  Execution.mixed (ticketLaw (Right d i h)) (fun ticket =>
    Execution.atom (lawAt d a hd i h hh table target excluded ticket.val)
      [.classical (ticketBits (Right d i h)), .quantumSearch ticket.val (table.data.size.log2 + 1)]
      (queryUsage d a i h table target excluded ticket.val))

theorem search_output (excluded : Option (Right d i h)) :
    (search d a hd i h hh table target excluded).output =
      DenseAlgorithmLaw.searchLaw (CompactWordSearch.domainPredicate d a i h hh table target excluded)
        (searchCap (Right d i h)) := by
  letI : NeZero (searchCap (Right d i h)) := ⟨(searchCap_pos (X := Right d i h)).ne'⟩
  rw [search, Execution.mixed_output]
  simp only [Execution.atom_output, lawAt_eq, ticketLaw]
  exact SearchTrace.searchLawAt_average _ _

noncomputable def afterFirst (o : Option (Right d i h)) : Execution (Option (Right d i h × Right d i h)) :=
  match o with
    | none => Execution.atom (pureLaw none) [] Usage.empty
    | some x => (search d a hd i h hh table target (some x)).mapped (Option.map (fun y => (x, y)))

noncomputable def pair : Execution (Option (Right d i h × Right d i h)) :=
  (search d a hd i h hh table target none).bind (afterFirst d a hd i h hh table target)

theorem pair_output : (pair d a hd i h hh table target).output =
    QuantumCompactSampler.capturedRightPairLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  have hc (o : Option (Right d i h)) :
      (match o with
        | none => Execution.atom (pureLaw (none : Option (Right d i h × Right d i h))) [] Usage.empty
        | some x => (search d a hd i h hh table target (some x)).mapped (Option.map (fun y => (x,y)))).output =
      (match o with
        | none => pureLaw none
        | some x => mapLaw
            (DenseAlgorithmLaw.searchLaw (CompactWordSearch.domainPredicate d a i h hh table target (some x))
              (searchCap (Right d i h))) (Option.map (fun y => (x,y)))) := by
    cases o <;> simp only [Execution.atom_output, Execution.mapped_output, search_output]
  rw [pair, Execution.bind_output, search_output]
  simp only [afterFirst, hc]
  apply SequentialPairLaw.law_eq_of_some
  rintro ⟨x,y⟩
  simp only [bindLaw, Fintype.sum_option, pureLaw, Option.noConfusion,
    ↓reduceIte, mul_zero, zero_add]
  simp_rw [SequentialPairLaw.map_pair_some]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [DenseAlgorithmLaw.searchLaw, QuantumCompactSampler.capturedRightPairLaw,
    SearchExecution.pairWeight, SearchExecution.outputWeight,
    CompactWordSearch.domainPredicate_first, CompactWordSearch.domainPredicate_second]
  simp


noncomputable def targetRun : Execution (Option (DigitBox d × DigitBox d)) :=
  (pair d a hd i h hh table target).mapped (fun o => o.bind (fun xy =>
    QuantumCompactSampler.capturedRecoverPair (split d a i h hh) ModularBoxSchedule.code table target xy.1 xy.2))

theorem targetRun_output : (targetRun d a hd i h hh table target).output =
    QuantumCompactSampler.capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  rw [targetRun, Execution.mapped_output, pair_output]
  rfl

end PESS.CompactSearchExecution
