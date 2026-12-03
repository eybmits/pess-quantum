module

public import PESS.DenseHybridPrimeResources
public import PESS.DirectHybridBackendResources
public import PESS.CountedDictionaryCost
public import PESS.CompactEnumerationCost
public import PESS.ClassicalCompactChoice

@[expose] public section

/-!
# The complete dense solver with contextual native quantum leaves

The literal chosen compact dictionary is prepared once. Its captured native
descriptors are shared by the eight direct attempts; the subsequent prime
stage uses the concrete native bin backend. Every quantum iteration count,
sample, prime label, early collision, and stopping decision is the same
finite history as the analyzed dense algorithm.
-/

namespace PESS.DenseHybridRun

open CountingBitAdditive CountingBitSplit CompactBoxSplit
open DenseBin DenseAlgorithmLaw HybridExecution DenseAlgorithmBinTrace

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

theorem prepared_strict {X : Type} (key : X → ℤ) (xs : List X)
    (h : (DenseAlgorithmDictionaryCost.prepareWithCost key xs).1.collision = none) :
    StrictMono (SortedDictionary.tableKey key (DenseAlgorithmDictionaryCost.prepareWithCost key xs).1) := by
  rw [DenseAlgorithmDictionaryCost.prepare_output] at h ⊢
  exact SortedDictionary.prepare_strict key xs h

def preparation (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :=
  let c := choice program S hS hSN
  CountedDictionaryCost.prepareWithCost
    (fun l : CarryCore.LowDigits (radix program) c.index c.lowSize =>
      DirectClassicalCost.leftKeyWithCost program c.index c.bits l.val)
    (leftInputs (radix program) c.index c.lowSize)

theorem preparation_output (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (preparation program S hS hSN).1 =
      (DenseAlgorithmDictionaryCost.prepareWithCost (chosenSplit program S hS hSN).leftKey
        (leftInputs (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize)).1 := by
  rw [preparation, CountedDictionaryCost.prepare_output]
  congr 2
  funext l
  exact DirectClassicalCost.leftKey_output program _ _ _ (choice program S hS hSN).power
    (chosen_bits_valid program S hS hSN) l

/-- Actual mixed-radix enumeration, executed key sorting, and measured early
collision copying. The record counter is a safe construction footprint. -/
def preprocessUse (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) : Usage :=
  let c := choice program S hS hSN
  let list := CompactEnumerationCost.enumerateWithCost (radix program) c.index c.lowSize
  let table := preparation program S hS hSN
  let collision := CompactEnumerationCost.collisionWithCost (radix program) c.index c.lowSize
    (radix_positive program) c.withinDigit table.1.collision
  let chosen := ClassicalCompactChoice.chooseRun (radix program) (radix_positive program) S hS
    (by simpa only [population_eq_card] using hSN)
  { classicalOps := chosen.cost + list.2 + table.2 + collision.2
    retainedRecords := 10 * ((programBounds program).length + 1) + list.2 + table.2 +
      list.1.length * ((programBounds program).length + 1) }

/-- Concrete preprocessing, repeated direct native search, and selected-prime
native search, with the original adaptive stopping rule. -/
noncomputable def run (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    HybridExecution.Execution (Option (InputBox program × InputBox program)) :=
  let c := choice program S hS hSN
  letI : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight _ (radix_positive program) c.index c.lowSize⟩
  let D := chosenSplit program S hS hSN
  let xs := leftInputs (radix program) c.index c.lowSize
  let table := DenseAlgorithmDictionaryCost.prepareWithCost (fun l => D.leftKey l) xs
  let setup := DirectHybridBackend.setupUse program c.index c.lowSize c.bits c.power
    (chosen_bits_valid program S hS hSN) table.1
  let body := match hc : table.1.collision with
    | some lr => HybridExecution.Execution.atom
        (pureLaw (some (CountingBitSplit.embed program S hS hSN lr.1,
          CountingBitSplit.embed program S hS hSN lr.2))) [] Usage.empty
    | none => ((DirectHybridBackend.direct program c.index c.lowSize c.bits c.power
        (chosen_bits_valid program S hS hSN) table.1
        (prepared_strict D.leftKey xs hc) S Δ).repeated 8).followed
          (DenseHybridPrime.prime program (primeExponent program S) S Δ)
  (body.retain (table.1.data.size + setup.retainedRecords)).prepend
    [.classical (table.2 + xs.length)]
    ((preprocessUse program S hS hSN).thenUse setup)

/-- Equality of the complete history record, not just equality of success probabilities. -/
theorem run_flow (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (run program S Δ hS hSN).flow = DenseAlgorithmEndToEnd.run program S Δ hS hSN := by
  let c := choice program S hS hSN
  letI : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight _ (radix_positive program) c.index c.lowSize⟩
  dsimp only [run, DenseAlgorithmEndToEnd.run, HybridExecution.Execution.prepend,
    HybridExecution.Execution.retain]
  split
  · simp_all only
    rfl
  · simp_all only [HybridExecution.Execution.followed, HybridExecution.Execution.repeated,
      DirectHybridBackend.direct_flow, DenseHybridPrime.prime_flow]
    congr 3
    exact DirectHybridBackend.direct_flow _ _ _ _ _ _ _ _ _ _

theorem run_output (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (run program S Δ hS hSN).output = CountingBitSplit.denseSolver program S Δ hS hSN := by
  rw [HybridExecution.Execution.output, run_flow, DenseAlgorithmEndToEnd.run_output]

theorem run_success (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ)
    (hF : Δ ≤ Fintype.card (InputBox program) - (Finset.univ.image (key program)).card) :
    (2 : ℝ) / 3 ≤ success (run program S Δ hS hSN).output := by
  rw [HybridExecution.Execution.output, run_flow]
  exact DenseAlgorithmEndToEnd.run_success program S Δ hS hSN hΔ hdense hF

theorem run_support (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (xy : InputBox program × InputBox program)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ key program xy.1 = key program xy.2)) :
    (run program S Δ hS hSN).output.weight (some xy) = 0 := by
  rw [HybridExecution.Execution.output, run_flow]
  exact DenseAlgorithmEndToEnd.run_support program S Δ hS hSN xy hbad

section Cyclic

variable {q : ℕ} [NeZero q]

noncomputable def cyclicRun (digits : List (List (CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) :
    HybridExecution.Execution (Option (DenseAlgorithmCyclic.Original digits × DenseAlgorithmCyclic.Original digits)) :=
  (run (CountingCyclic.augmentedProgram digits (CountingCyclic.paddingHeight digits))
    (2 * S) (CountingCyclic.paddingExcess digits Δ) (by omega)
    (DenseAlgorithmCyclic.padded_budget_lt digits S hSN)).mapped
    (Option.map (fun xy =>
      (CountingCyclic.project digits (CountingCyclic.paddingHeight digits)
        (DenseAlgorithmCyclic.paddingHeight_pos digits) xy.1,
      CountingCyclic.project digits (CountingCyclic.paddingHeight digits)
        (DenseAlgorithmCyclic.paddingHeight_pos digits) xy.2)))

theorem cyclicRun_flow (digits : List (List (CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) :
    (cyclicRun digits S Δ hS hSN).flow = DenseAlgorithmEndToEnd.cyclicRun digits S Δ hS hSN := by
  dsimp only [cyclicRun, DenseAlgorithmEndToEnd.cyclicRun, HybridExecution.Execution.mapped]
  rw [run_flow]

theorem cyclicRun_output (digits : List (List (CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) :
    (cyclicRun digits S Δ hS hSN).output = DenseAlgorithmCyclic.solver digits S Δ hS hSN := by
  rw [HybridExecution.Execution.output, cyclicRun_flow, DenseAlgorithmEndToEnd.cyclicRun_output]

end Cyclic

end PESS.DenseHybridRun
