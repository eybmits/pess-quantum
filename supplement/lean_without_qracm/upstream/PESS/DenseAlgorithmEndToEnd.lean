module

public import PESS.DenseAlgorithmRankExecution
public import PESS.DenseAlgorithmPreprocessCost
public import PESS.CountingBitSplit
public import PESS.DenseAlgorithmCyclic

@[expose] public section

/-!
# One dense-algorithm history determines both output and charged operations

This module connects the complete dense output law to the same histories
whose classical constructors and capped search tickets are counted. The
prime list and compact left dictionary are constructed once; a selected
suffix table is constructed for each trial and captured by its decoder.
The counters are word/decoder macro counts. They are not, by definition,
primitive gate counts; the latter require the separate compiler refinement.
-/

namespace PESS.DenseAlgorithmEndToEnd

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmExecution
open PESS.DenseAlgorithmMixture PESS.DenseAlgorithmTape PESS.DenseAlgorithmBinTrace
open PESS.CountingBitAdditive PESS.PrimeHashList

private theorem bind_map_right {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    [DecidableEq B] (p : Law Z) (f : Z → Law A) (g : A → B) :
    bindLaw p (fun z => mapLaw (f z) g) = mapLaw (bindLaw p f) g := by
  apply law_eq_of_expect
  intro h
  simp only [bind_expect, PESS.DenseAlgorithmLaw.map_expect]

section Direct

variable {X L R K : Type} [AddGroup K] [DecidableEq K]
  [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- The fixed ticket is used by both the Born law and its recorded query trace. -/
noncomputable def direct (D : PESS.CompactDictionary.Split X L R K)
    (code : K → ℤ) (table : PESS.SortedDictionary.Prepared L) (S Δ : ℕ) :
    Execution (Option (X × X)) :=
  let Q := PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ
  letI : NeZero Q := ⟨(PESS.SearchBudget.rationalCap_pos _ _ _).ne'⟩
  Execution.mixed (PESS.PrimeHash.uniformLaw (Fin Q)) (fun ticket =>
    Execution.atom
      (mapLaw
        (PESS.SearchTrace.searchLawAt
          (fun u => (PESS.DenseAlgorithmDirect.capturedRecoverPair D code table u).isSome)
          ticket.val)
        (fun o => o.bind (PESS.DenseAlgorithmDirect.capturedRecoverPair D code table)))
      [.classical (Q.log2 + 1), .quantumSearch ticket.val (table.data.size.log2 + 1)])

theorem direct_output (D : PESS.CompactDictionary.Split X L R K)
    (code : K → ℤ) (table : PESS.SortedDictionary.Prepared L) (S Δ : ℕ) :
    (direct D code table S Δ).output =
      PESS.DenseAlgorithmDirect.directAttemptPrepared D code table S Δ := by
  let Q := PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ
  let : NeZero Q := ⟨(PESS.SearchBudget.rationalCap_pos _ _ _).ne'⟩
  unfold direct
  rw [Execution.mixed_output]
  simp only [Execution.atom_output]
  rw [bind_map_right, PESS.SearchTrace.searchLawAt_average]
  rfl

theorem direct_bounded (D : PESS.CompactDictionary.Split X L R K)
    (code : K → ℤ) (table : PESS.SortedDictionary.Prepared L) (S Δ : ℕ) :
    (direct D code table S Δ).Bounded
      ((PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ).log2 + 1 +
        (2 * PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ + 1) *
          (table.data.size.log2 + 2) : ℕ) := by
  apply Execution.mixed_bounded
  intro ticket outcome
  have h := ticket.isLt
  change ((List.map Event.count _).sum : ℝ) ≤ _
  simp only [Execution.atom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count,
    add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hticket : (ticket.val : ℝ) ≤
      PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ := by exact_mod_cast h.le
  have hm := mul_le_mul_of_nonneg_right hticket
    (show (0 : ℝ) ≤ table.data.size.log2 + 2 by positivity)
  nlinarith

end Direct

/-- Prepare exactly the chosen prime's suffix table, then retain it through the bin run. -/
noncomputable def selected (program : Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) (z : Choice j) :
    Execution (Option (InputBox program × InputBox program)) :=
  let c := PESS.CountingRankerCost.selected program j primes hprimes z
  (PESS.DenseAlgorithmRankExecution.run c.1 (key program)
    (sampleSize j) (searchBound (Fintype.card (InputBox program)) S)
    (numerator S Δ) (Fintype.card (InputBox program))).prepend [.classical c.2]

theorem selected_output (program : Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) (z : Choice j) :
    (selected program j S Δ primes hprimes z).output =
      (primeRanker program j z).attempt (key program) (sampleSize j)
        (searchBound (Fintype.card (InputBox program)) S) (numerator S Δ)
        (Fintype.card (InputBox program)) := by
  rw [selected, Execution.prepend_output, PESS.DenseAlgorithmRankExecution.run_output,
    PESS.CountingRankerCost.selected_output]

/-- Independent prime-index and padded-label bits select the actual costed bin. -/
noncomputable def primeAttempt (program : Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) :
    Execution (Option (InputBox program × InputBox program)) :=
  (Execution.mixed (PESS.DenseAlgorithmFibers.primeLaw j) (selected program j S Δ primes hprimes)).prepend
    [.classical (j + rangeExponent j)]

theorem primeAttempt_output (program : Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) :
    (primeAttempt program j S Δ primes hprimes).output =
      PESS.DenseAlgorithmMixture.primeAttempt (key program) Finset.univ j S Δ
        (primeRanker program j) := by
  rw [primeAttempt, Execution.prepend_output, Execution.mixed_output]
  simp only [selected_output]
  rfl

/-- Generate the sieve table once, and reuse it in every independent capped trial. -/
noncomputable def prime (program : Program) (j S Δ : ℕ) :
    Execution (Option (InputBox program × InputBox program)) :=
  let c := PESS.PrimeHashCost.tableWithCost j
  ((primeAttempt program j S Δ c.1 (PESS.PrimeHashCost.table_output j)).repeated
    (repetitions j S)).prepend [.classical c.2]

theorem prime_output (program : Program) (j S Δ : ℕ) :
    (prime program j S Δ).output = fewPairsSolver program j S Δ := by
  rw [prime, Execution.prepend_output, Execution.repeated_output, primeAttempt_output]
  rfl

/-- Costed left-table preparation and both moment regimes, with the actual stopping rule. -/
noncomputable def run (program : Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    Execution (Option (InputBox program × InputBox program)) :=
  let c := PESS.CountingBitSplit.choice program S hS hSN
  letI : Nonempty (PESS.CompactBoxSplit.Right (PESS.CountingBitSplit.radix program)
      c.index c.lowSize) :=
    ⟨PESS.CompactBoxSplit.zeroRight _ (PESS.CountingBitSplit.radix_positive program) c.index c.lowSize⟩
  let D := PESS.CountingBitSplit.chosenSplit program S hS hSN
  let xs := PESS.CompactBoxSplit.leftInputs (PESS.CountingBitSplit.radix program) c.index c.lowSize
  let table := PESS.DenseAlgorithmDictionaryCost.prepareWithCost (fun l => D.leftKey l) xs
  let body := match table.1.collision with
    | some lr => Execution.atom
        (pureLaw (some (PESS.CountingBitSplit.embed program S hS hSN lr.1,
          PESS.CountingBitSplit.embed program S hS hSN lr.2))) []
    | none => ((direct D id table.1 S Δ).repeated 8).followed
        (prime program (primeExponent program S) S Δ)
  body.prepend [.classical (table.2 + xs.length)]

/-- The output law and the charged execution are proved to be the same algorithm. -/
theorem run_output (program : Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (run program S Δ hS hSN).output = PESS.CountingBitSplit.denseSolver program S Δ hS hSN := by
  let c := PESS.CountingBitSplit.choice program S hS hSN
  let : Nonempty (PESS.CompactBoxSplit.Right (PESS.CountingBitSplit.radix program)
      c.index c.lowSize) :=
    ⟨PESS.CompactBoxSplit.zeroRight _ (PESS.CountingBitSplit.radix_positive program) c.index c.lowSize⟩
  dsimp only [run]
  rw [Execution.prepend_output]
  simp only [PESS.DenseAlgorithmDictionaryCost.prepare_output]
  dsimp only [PESS.CountingBitSplit.denseSolver, PESS.DenseAlgorithmFull.solverLaw]
  split
  · rw [Execution.atom_output]
    simp_all only [PESS.CompactDictionary.prepared, id_eq]
  · rw [Execution.followed_output, Execution.repeated_output, direct_output, prime_output]
    simp_all only [PESS.CompactDictionary.prepared, PESS.DenseAlgorithmFull.combinedLaw,
      PESS.DenseAlgorithmDirect.directSolver, PESS.DenseAlgorithmDirect.directAttempt,
      fewPairsSolver, id_eq]
    rfl

theorem run_success (program : Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ)
    (hF : Δ ≤ Fintype.card (InputBox program) - (Finset.univ.image (key program)).card) :
    (2 : ℝ) / 3 ≤ success (run program S Δ hS hSN).output := by
  rw [run_output]
  exact PESS.CountingBitSplit.denseSolver_success program S Δ hS hSN hΔ hdense hF

theorem run_support (program : Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (xy : InputBox program × InputBox program)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ key program xy.1 = key program xy.2)) :
    (run program S Δ hS hSN).output.weight (some xy) = 0 := by
  rw [run_output]
  exact PESS.CountingBitSplit.denseSolver_support program S Δ hS hSN xy hbad

section Cyclic

variable {q : ℕ} [NeZero q]

/-- Cyclic execution is the costed padded integer execution with its proved witness projection. -/
noncomputable def cyclicRun (digits : List (List (PESS.CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (PESS.DenseAlgorithmCyclic.Original digits)) :
    Execution (Option (PESS.DenseAlgorithmCyclic.Original digits × PESS.DenseAlgorithmCyclic.Original digits)) :=
  (run (PESS.CountingCyclic.augmentedProgram digits (PESS.CountingCyclic.paddingHeight digits))
    (2 * S) (PESS.CountingCyclic.paddingExcess digits Δ) (by omega)
    (PESS.DenseAlgorithmCyclic.padded_budget_lt digits S hSN)).mapped
    (Option.map (fun xy =>
      (PESS.CountingCyclic.project digits (PESS.CountingCyclic.paddingHeight digits)
        (PESS.DenseAlgorithmCyclic.paddingHeight_pos digits) xy.1,
      PESS.CountingCyclic.project digits (PESS.CountingCyclic.paddingHeight digits)
        (PESS.DenseAlgorithmCyclic.paddingHeight_pos digits) xy.2)))

theorem cyclicRun_output (digits : List (List (PESS.CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (PESS.DenseAlgorithmCyclic.Original digits)) :
    (cyclicRun digits S Δ hS hSN).output = PESS.DenseAlgorithmCyclic.solver digits S Δ hS hSN := by
  rw [cyclicRun, Execution.mapped_output, run_output]
  rfl

end Cyclic

end PESS.DenseAlgorithmEndToEnd
