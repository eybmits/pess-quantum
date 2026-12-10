import Analysis.ConcreteAllocatorModularOuter
import Analysis.ConcreteAllocatorModularDenseShape
import Analysis.ConcreteAllocatorOriginal

/-! The signed original-input variant records the ordinary buffers of both
packed phases and its prefix preparation on the same input execution. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure PaperModular
open IntegerWordArena IntegerHeadlineBudget IntegerHeadlineThreshold IntegerPhaseMemory
open DenseBin DenseAlgorithmLaw Polynomial ConcreteAllocatorExecution
open ModularWorkBudget IntegerRunResources

noncomputable section
open Classical
set_option maxHeartbeats 30000
set_option maxRecDepth 8000

private def recordPhase {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {K b : ℕ}
    (P : Phase p K b) (peak : P.exec.History → ℕ) : Phase p K b :=
  ⟨recordPeak P.exec peak,P.output,P.work,P.quantum⟩

private theorem recordPhase_words {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {K b M : ℕ}
    (P : Phase p K b) (peak : P.exec.History → ℕ)
    (bound : ∀ h, peak h ≤ M) : WordsBound (recordPhase P peak).exec M :=
  bound

private def modularLowPhase (n : ℕ) (state : ConcreteAllocator.State n)
    (held : state.live ≤ preprocessingCells n) : ModularWorstCase.MeasuredPhase n := by
  intro q hq l r fits len split small red
  let P := @selectedModularLow n state held q hq l r fits len split small red
  have equal := selectedModularLow_eq n state held
  have same : P.exec = (ModularLowWork.phase n q l r fits len split small red).exec := by
    exact congrArg (fun phase : ModularWorstCase.MeasuredPhase n => (@phase q hq l r fits len split small red).exec) equal
  exact recordPhase P (fromSameHistory same (measuredJournalPeak n l r q (rad_le _)))

private theorem modularLowPhase_words (n : ℕ) (state : ConcreteAllocator.State n)
    (held : state.live ≤ preprocessingCells n) :
    ∀ q [NeZero q] l r fits len split small red, WordsBound
      ((modularLowPhase n state held) q l r fits len split small red).exec (70*capacity n+12) := by
  intro q _ l r fits len split small red
  unfold modularLowPhase
  apply recordPhase_words
  intro h
  exact (measured_journal_peak n l r q fits len split small red _ _).trans (by omega)

private def modularDensePhase (n : ℕ) (state : ConcreteAllocator.State n)
    (held : state.live ≤ preprocessingCells n) : ModularWorstCase.DensePhase n := by
  intro q ws len fit red
  let z := PaddedDense.padded ws q
  let dims := IntegerSmallResources.padded_dimensions n q ws len fit red
  let hl : z.length≤maxLen n := dims.1.trans (by unfold maxLen; omega)
  let P := selectedModularDense n q ws len fit red state held
  have same := congrArg Phase.exec (selectedModularDense_eq n q ws len fit red state held)
  have shape := modular_dense_shape n q ws len fit red hl dims.2
  exact recordPhase P (fromSameHistory (same.trans shape) (denseJournalPeak n z))

private theorem modularDensePhase_words (n : ℕ) (state : ConcreteAllocator.State n)
    (held : state.live ≤ preprocessingCells n) :
    ∀ q ws len fit red, WordsBound
      ((modularDensePhase n state held) q ws len fit red).exec (70*capacity n+12) := by
  intro q ws len fit red
  unfold modularDensePhase
  apply recordPhase_words
  intro h
  let dims := IntegerSmallResources.padded_dimensions n q ws len fit red
  have hl : (PaddedDense.padded ws q).length≤maxLen n := dims.1.trans (by unfold maxLen; omega)
  exact dense_journal_peak n (PaddedDense.padded ws q) hl dims.2 _

/-- Run the signed original-input solver with the tracked packed callbacks,
and retain a classical allowance for the original signed prefix work. -/
def recordedModular {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :=
  let v := ambient (prefixLength q)
  let state := ConcreteAllocatorDense.setupState v
  let held := (ConcreteAllocatorDense.setup_live v).le
  (ModularWorstCase.runWith q a hp (modularLowPhase v state held) (modularDensePhase v state held)).retain
    (preprocessingCells v)

theorem recorded_modular_words {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let v := ambient (prefixLength q)
    WordsBound (recordedModular q a hp) (preprocessingCells v+(70*capacity v+12)) := by
  unfold recordedModular
  dsimp only
  intro history
  apply Nat.add_le_add_left
  exact modular_outer_words q a hp _ _ _ (modularLowPhase_words _ _ _) (modularDensePhase_words _ _ _) history

theorem recorded_modular_output {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    (recordedModular q a hp).output = (ModularWorstCase.run q a hp).output := modular_outer_output q a hp _ _

end
end PESS.ConcreteAllocatorTrackedWorkspace
