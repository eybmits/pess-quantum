module

public import PESS.KernelNativeSmallSpace
public import PESS.CompactPreprocessing
public import PESS.ClassicalCompactChoice
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The complete implemented modular small-box branch

The crossing digit is found by the counted scan, the left dictionary is
actually enumerated and sorted, and an internal collision is returned by
the counted coordinate-copy routine.  Otherwise the very same table is
retained throughout all numerical guesses and adaptive witness searches.
-/

namespace PESS.NativeSmallBoxExecution

open CarryCore CompactBoxSplit StabilityProfile KernelStructure KernelDomain
open DenseBin DenseAlgorithmLaw HybridExecution QuantumUniformSolver

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)

def tableFootprint (N : ℕ) : ℕ := 8*(m+1)*(N+1)

noncomputable def afterTable (i : Fin m) (h : ℕ) (hh : 0 < h) (hhd : h ≤ d i)
    [Nonempty (Right d i h)] (table : SortedDictionary.Prepared (LowDigits d i h))
    (Delta : ℕ) : Execution (Option (DigitBox d × DigitBox d)) :=
  match table.collision with
  | none => NativeSmallExecution.schedule d a hd i h hh table (guessSchedule Delta)
      (NativeNumericSchedule.guesses_positive Delta)
  | some pair =>
      let copied := CompactEnumerationCost.collisionWithCost d i h hd hhd (some pair)
      Execution.atom (pureLaw copied.1) []
        { classicalOps := copied.2, retainedRecords := 2*m+3 }

theorem afterTable_output (i : Fin m) (h : ℕ) (hh : 0 < h) (hhd : h ≤ d i)
    [Nonempty (Right d i h)] (table : SortedDictionary.Prepared (LowDigits d i h))
    (Delta : ℕ) : (afterTable d a hd i h hh hhd table Delta).output =
    match table.collision with
    | none => NativeCompactSchedule.schedule d a hd i h hh table (guessSchedule Delta)
    | some lr => pureLaw (some (includeLow d i h hd hhd lr.1, includeLow d i h hd hhd lr.2)) := by
  unfold afterTable
  cases hc : table.collision with
  | none => exact NativeSmallExecution.schedule_output d a hd i h hh table _ _
  | some pair =>
      rw [Execution.atom_output, CompactEnumerationCost.collision_output]
      rfl

theorem afterTable_work (i : Fin m) (h : ℕ) (hh : 0 < h) (hhd : h ≤ d i)
    [Nonempty (Right d i h)] (table : SortedDictionary.Prepared (LowDigits d i h))
    (Delta : ℕ) : (afterTable d a hd i h hh hhd table Delta).WorkBound
      ((NativeSmallExecution.scheduleWork d a i h table (guessSchedule Delta)+10*(m+1) : ℕ) : ℝ) := by
  unfold afterTable
  cases hc : table.collision with
  | none =>
      apply Execution.workBound_mono _ (NativeSmallExecution.schedule_workBound d a hd i h hh table _ _)
      rw [Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
  | some pair =>
      intro outcome
      have hcopy := CompactEnumerationCost.collision_cost d i h hd hhd (some pair)
      change ((CompactEnumerationCost.collisionWithCost d i h hd hhd (some pair)).2 : ℝ) ≤ _
      exact_mod_cast hcopy.trans (Nat.le_add_left _ _)

theorem afterTable_space (i : Fin m) (h : ℕ) (hh : 0 < h) (hhd : h ≤ d i)
    [Nonempty (Right d i h)] (table : SortedDictionary.Prepared (LowDigits d i h))
    (Delta bits records : ℕ)
    (hsource : ∀B ∈ guessSchedule Delta,
      NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B ≤ bits)
    (hquery : CompactExecutionBounds.activeCap (q := q) d i h table ≤ bits)
    (hrecords : CompactMeasuredExecution.recordsCap d i h table ≤ records)
    (hcopy : 2*m+3 ≤ records) :
    (afterTable d a hd i h hh hhd table Delta).SpaceBound bits records := by
  unfold afterTable
  cases hc : table.collision with
  | none => exact NativeSmallExecution.schedule_space d a hd i h hh table _ _ _ _ hsource hquery hrecords
  | some pair => intro outcome; exact ⟨Nat.zero_le _, hcopy⟩

noncomputable def fromChoice {S : ℕ} (c : Choice d S) (Delta : ℕ) :
    Execution (Option (DigitBox d × DigitBox d)) :=
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let prepared := CompactPreprocessing.prepareWithCost d a c.index c.lowSize
  let table := prepared.1
  ((afterTable d a hd c.index c.lowSize c.positive c.withinDigit table Delta).retain
    (tableFootprint (m := m) table.data.size)).prepend []
      { classicalOps := prepared.2+1,
        retainedRecords := tableFootprint (m := m) table.data.size }

noncomputable def small (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : Execution (Option (DigitBox d × DigitBox d)) :=
  let choice := ClassicalCompactChoice.chooseRun d hd S hS hSN
  (fromChoice d a hd choice.value Delta).prepend []
    { classicalOps := choice.cost, retainedRecords := 10*(m+1) }

theorem small_output (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : (small d a hd S hS hSN Delta).output =
    NativeCompactSchedule.smallLaw d a hd S hS hSN Delta := by
  rw [small, Execution.prepend_output, ClassicalCompactChoice.chooseRun_value]
  unfold fromChoice
  simp only [Execution.prepend_output, Execution.retain_output]
  rw [CompactPreprocessing.prepare_output d a _ _ (choose d hd S hS hSN).positive]
  rw [afterTable_output]
  unfold NativeCompactSchedule.smallLaw
  dsimp only
  split <;> simp_all only

noncomputable def workBudget (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) (Delta : ℕ) : ℕ :=
  let c := choose d hd S hS hSN
  (ClassicalCompactChoice.chooseRun d hd S hS hSN).cost+
    (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+
    NativeSmallExecution.scheduleWork d a c.index c.lowSize
      (NativeCompactCost.chosenTable d a hd S hS hSN) (guessSchedule Delta)+10*(m+1)

theorem small_workBound (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) (Delta : ℕ) :
    (small d a hd S hS hSN Delta).WorkBound (workBudget d a hd S hS hSN Delta : ℝ) := by
  rw [small, ClassicalCompactChoice.chooseRun_value]
  let c := choose d hd S hS hSN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let prepared := CompactPreprocessing.prepareWithCost d a c.index c.lowSize
  have ha := afterTable_work d a hd c.index c.lowSize c.positive c.withinDigit prepared.1 Delta
  have hb' := Execution.prepend_workBound
    ((afterTable d a hd c.index c.lowSize c.positive c.withinDigit prepared.1 Delta).retain
      (tableFootprint (m := m) prepared.1.data.size)) []
    { classicalOps := prepared.2+1,
      retainedRecords := tableFootprint (m := m) prepared.1.data.size } _ ha
  have hb := Execution.prepend_workBound (fromChoice d a hd c Delta) []
    { classicalOps := (ClassicalCompactChoice.chooseRun d hd S hS hSN).cost,
      retainedRecords := 10*(m+1) } _ hb'
  have hp : prepared.1 = NativeCompactCost.chosenTable d a hd S hS hSN :=
    CompactPreprocessing.prepare_output d a c.index c.lowSize c.positive
  convert hb using 1
  unfold workBudget Usage.work
  dsimp only
  simp only [Nat.add_zero, Nat.cast_add]
  rw [hp]
  ring

end PESS.NativeSmallBoxExecution
