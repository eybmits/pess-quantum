module

public import PESS.HybridSequential
public import PESS.ClassicalCoordinates
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Counted classical postmeasurement processing

The selected outcome is passed to a concrete classical routine.  Its
arithmetic trace is charged on the same execution history as the quantum
measurement that supplied the outcome.  `records` bounds the live classical
scratch of that routine; native quantum workspace is released before it.
-/

namespace PESS.HybridExecution.Execution

open DenseBin DenseAlgorithmLaw ClassicalCoordinates

variable {A B : Type} [Fintype A] [Fintype B]

def processed (e : HybridExecution.Execution A) (f : A → Run B)
    (records : ℕ) : HybridExecution.Execution B where
  flow := e.flow.mapped (fun a => (f a).value)
  usage h := (e.usage h).thenUse
    { classicalOps := (f (e.flow.result h)).cost, retainedRecords := records }

theorem processed_output [DecidableEq A] [DecidableEq B]
    (e : HybridExecution.Execution A) (f : A → Run B) (records : ℕ) :
    (e.processed f records).output = mapLaw e.output (fun a => (f a).value) :=
  DenseAlgorithmExecution.Execution.mapped_output e.flow _

theorem processed_workBound (e : HybridExecution.Execution A) (f : A → Run B)
    (records K : ℕ) (b : ℝ) (he : e.WorkBound b) (hf : ∀a, (f a).cost ≤ K) :
    (e.processed f records).WorkBound (b+K) := by
  intro h
  change (((e.usage h).thenUse _).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Nat.cast_add]
  apply add_le_add (he h)
  simpa only [Usage.work, Nat.add_zero] using
    (show ((f (e.flow.result h)).cost : ℝ) ≤ K by exact_mod_cast hf _)

theorem processed_space (e : HybridExecution.Execution A) (f : A → Run B)
    (bits records scratch : ℕ) (he : e.SpaceBound bits records) :
    (e.processed f scratch).SpaceBound bits (max records scratch) := by
  intro h
  constructor
  · simpa only [processed, Usage.thenUse, Nat.max_zero] using (he h).1
  · exact max_le (le_trans (he h).2 (le_max_left ..)) (le_max_right ..)

theorem prepend_workBound (e : HybridExecution.Execution A)
    (events : List DenseAlgorithmBinTrace.Event) (u : Usage) (b : ℝ) (he : e.WorkBound b) :
    (e.prepend events u).WorkBound ((u.work : ℝ)+b) := by
  intro h
  change ((u.thenUse (e.usage h)).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Nat.cast_add]
  exact add_le_add (le_refl _) (he h)

theorem workBound_mono (e : HybridExecution.Execution A) {b c : ℝ}
    (he : e.WorkBound b) (hbc : b ≤ c) : e.WorkBound c := fun h => (he h).trans hbc

theorem prepend_space (e : HybridExecution.Execution A)
    (events : List DenseAlgorithmBinTrace.Event) (u : Usage) (bits records : ℕ)
    (he : e.SpaceBound bits records) (hu : u.SpaceBound bits records) :
    (e.prepend events u).SpaceBound bits records :=
  fun h => Usage.thenUse_space _ _ _ _ hu (he h)

theorem space_mono (e : HybridExecution.Execution A) {bits records bits' records' : ℕ}
    (he : e.SpaceBound bits records) (hb : bits ≤ bits') (hr : records ≤ records') :
    e.SpaceBound bits' records' := fun h => ⟨(he h).1.trans hb, (he h).2.trans hr⟩

end PESS.HybridExecution.Execution
