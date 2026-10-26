module

public import PESS.RankedHybridTransport
public import PESS.DenseAlgorithmEndToEnd
public import PESS.LiveTableResources
public import PESS.DenseTicketCoins

@[expose] public section

/-!
# The selected-prime and repeated dense stages with native bin execution

The chosen counter is constructed once and retained by the concrete native
backend. Its sampled dictionary and every quantum iteration ticket remain
part of the original finite history. Padded prime labels execute only the
empty classical branch. All complete flow records, including their traces,
are exactly the already analyzed dense execution.
-/

namespace PESS.DenseHybridPrime

open CountingBitAdditive CountingBox CountingEncoding
open DenseAlgorithmRanked DenseAlgorithmMixture PrimeHashList
open DenseAlgorithmBinTrace DenseBin DenseAlgorithmLaw HybridExecution

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

section Residue
variable {p : ℕ} [NeZero p]

def certified (program : CountingBitAdditive.Program) (r : ZMod p) :
    Certified (reduced p program) r :=
  ⟨(CountingCost.prepareWithCost (reduced p program) r).1,
    CountingCost.prepare_output (reduced p program) r⟩

theorem prepared_eq (program : CountingBitAdditive.Program) (r : ZMod p) :
    (CountingRankerCost.prepared (reduced p program) r).1 = (certified program r).ranked := rfl

noncomputable def residueBody (program : CountingBitAdditive.Program) (r : ZMod p)
    (k B num den : ℕ) : HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  (BinHybridBackend.run program (certified program r) k B num den).mapped
    (fun o => o.map (Prod.map (boxEquiv p program) (boxEquiv p program)))

theorem residueBody_flow (program : CountingBitAdditive.Program) (r : ZMod p)
    (k B num den : ℕ) : (residueBody program r k B num den).flow =
      DenseAlgorithmRankExecution.run (CountingRankerCost.residue program r).1 (key program) k B num den := by
  dsimp only [residueBody, HybridExecution.Execution.mapped]
  rw [BinHybridBackend.run_flow]
  have hk : (fun x => key program (boxEquiv p program x)) = FixedPredicateExecution.signedKey program := by
    funext x
    simp only [key, boxEquiv_toList, FixedPredicateExecution.signedKey]
  rw [← hk, RankedHybridTransport.run_map]
  dsimp only [CountingRankerCost.residue]
  rw [RankedHybridTransport.run_castDomain, prepared_eq]

end Residue

section Empty

variable {X : Type} [Fintype X] [DecidableEq X] {domain : Finset X}

private theorem cast_zero_trace (n w : ℕ) [NeZero n] (hn : n = 2 ^ w)
    (key : Fin n → ℤ) (b : ℕ) (hb : b ≤ n) (hz : b = 0) (k B num den : ℕ)
    (h : (DenseAlgorithmRankExecution.castRun n w hn key b hb k B num den).History) :
    traceCount ((DenseAlgorithmRankExecution.castRun n w hn key b hb k B num den).trace h) = 0 := by
  subst n
  subst b
  simp [DenseAlgorithmRankExecution.castRun, DenseAlgorithmBinExecution.run,
    DenseAlgorithmExecution.Execution.atom, DenseAlgorithmBinPhysical.enumerationTrace,
    DenseAlgorithmBinPhysical.enumerate, prepareRanks, DenseAlgorithmDictionaryCost.prepareWithCost,
    SortCost.sortWithCost, DenseAlgorithmDictionaryCost.adjacentWithCost, traceCount, Event.count]

theorem zero_trace (D : Ranked domain) (hz : D.size = 0) (key : X → ℤ) (k B num den : ℕ)
    (h : (DenseAlgorithmRankExecution.run D key k B num den).History) :
    traceCount ((DenseAlgorithmRankExecution.run D key k B num den).trace h) = 0 := by
  exact cast_zero_trace (QuantumPaddedExecution.sourceDimension D.size)
    (DenseAlgorithmRankExecution.dimensionBits D.size) (DenseAlgorithmRankExecution.dimension_eq D.size)
    (D.rankKey key) D.size D.size_le_dimension hz k B num den h

/-- A zero-sized bin enumerates an empty numerical range and has no quantum
branch. Its exact trace is zero; no generic predicate implementation is used. -/
noncomputable def zeroRun (D : Ranked domain) (hz : D.size = 0) (key : X → ℤ) (k B num den : ℕ) :
    HybridExecution.Execution (Option (X × X)) where
  flow := DenseAlgorithmRankExecution.run D key k B num den
  usage := fun _ => Usage.empty

theorem zeroRun_overhead (D : Ranked domain) (hz : D.size = 0) (key : X → ℤ) (k B num den : ℕ)
    (factor : ℝ) (hf : 0 ≤ factor) : (zeroRun D hz key k B num den).Overhead factor := by
  intro h
  simp only [zeroRun, Usage.empty, Usage.work, Nat.add_zero, Nat.cast_zero]
  exact mul_nonneg hf (Nat.cast_nonneg _)

end Empty

theorem size_castDomain {X : Type} [DecidableEq X] {domain target : Finset X}
    (D : Ranked domain) (h : domain = target) : (D.castDomain h).size = D.size := by
  cases h
  rfl

noncomputable def selectedPrime (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (z : Choice j) (p : ℕ) (hpEq : p = primeAt j z.1) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  let c := CountingRankerCost.selectedPrime program j z p hpEq
  have hp := primeList_spec j p (hpEq ▸ primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  let body := if ht : z.2.val < p then
      (residueBody program (z.2.val : ZMod p) (sampleSize j)
        (searchBound (Fintype.card (InputBox program)) S) (numerator S Δ) (Fintype.card (InputBox program))
        ).retain (LiveTableResources.counterRecords (certified program (z.2.val : ZMod p)).table)
    else zeroRun c.1 (by
      dsimp only [c, CountingRankerCost.selectedPrime]
      rw [dif_neg ht, size_castDomain]
      rfl) (key program) (sampleSize j)
        (searchBound (Fintype.card (InputBox program)) S) (numerator S Δ) (Fintype.card (InputBox program))
  body.prepend [.classical c.2]
    (HybridBinExecution.classicalUse (c.2 + DenseTicketCoins.count program S Δ))

theorem selectedPrime_flow (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (z : Choice j) (p : ℕ) (hpEq : p = primeAt j z.1) :
    (selectedPrime program j S Δ z p hpEq).flow =
      (DenseAlgorithmRankExecution.run (CountingRankerCost.selectedPrime program j z p hpEq).1 (key program)
        (sampleSize j) (searchBound (Fintype.card (InputBox program)) S) (numerator S Δ)
        (Fintype.card (InputBox program))).prepend [.classical (CountingRankerCost.selectedPrime program j z p hpEq).2] := by
  have hp := primeList_spec j p (hpEq ▸ primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  dsimp only [selectedPrime, HybridExecution.Execution.prepend, HybridExecution.Execution.retain]
  split_ifs with ht
  · rw [residueBody_flow]
    congr 1
    dsimp only [CountingRankerCost.selectedPrime]
    rw [dif_pos ht, RankedHybridTransport.run_castDomain]
  · rfl

noncomputable def selected (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) (z : Choice j) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  selectedPrime program j S Δ z primes[z.1] (by rw [hprimes]; exact primeTable_read j z.1)

theorem selected_flow (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) (z : Choice j) :
    (selected program j S Δ primes hprimes z).flow =
      DenseAlgorithmEndToEnd.selected program j S Δ primes hprimes z :=
  selectedPrime_flow program j S Δ z _ _

noncomputable def primeAttempt (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  (HybridExecution.Execution.mixed (DenseAlgorithmFibers.primeLaw j) (selected program j S Δ primes hprimes)).prepend
    [.classical (j + rangeExponent j)] (HybridBinExecution.classicalUse (j + rangeExponent j))

theorem primeAttempt_flow (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) :
    (primeAttempt program j S Δ primes hprimes).flow = DenseAlgorithmEndToEnd.primeAttempt program j S Δ primes hprimes := by
  dsimp only [primeAttempt, HybridExecution.Execution.prepend, HybridExecution.Execution.mixed,
    DenseAlgorithmEndToEnd.primeAttempt]
  simp only [selected_flow]

noncomputable def prime (program : CountingBitAdditive.Program) (j S Δ : ℕ) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  let c := PrimeHashCost.tableWithCost j
  (((primeAttempt program j S Δ c.1 (PrimeHashCost.table_output j)).repeated (repetitions j S)).retain c.1.size).prepend
    [.classical c.2] { classicalOps := c.2, retainedRecords := LiveTableResources.sieveRecords j }

theorem prime_flow (program : CountingBitAdditive.Program) (j S Δ : ℕ) :
    (prime program j S Δ).flow = DenseAlgorithmEndToEnd.prime program j S Δ := by
  dsimp only [prime, HybridExecution.Execution.prepend, HybridExecution.Execution.repeated,
    HybridExecution.Execution.retain, DenseAlgorithmEndToEnd.prime]
  rw [primeAttempt_flow]

theorem prime_output (program : CountingBitAdditive.Program) (j S Δ : ℕ) :
    (prime program j S Δ).output = fewPairsSolver program j S Δ := by
  rw [HybridExecution.Execution.output, prime_flow, DenseAlgorithmEndToEnd.prime_output]

end PESS.DenseHybridPrime
