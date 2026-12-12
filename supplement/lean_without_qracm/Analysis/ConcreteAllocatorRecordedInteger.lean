import Analysis.ConcreteAllocatorReachRAM
import Analysis.ConcreteAllocatorOriginalSpace
import Analysis.ConcreteAllocatorOriginal

/-! Record the reached ordinary phases through the original stopped
integer workflow. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure
open IntegerWordArena IntegerHeadlineBudget IntegerHeadlineThreshold IntegerPhaseMemory
open DenseBin DenseAlgorithmLaw Polynomial ConcreteAllocatorExecution

noncomputable section
open Classical
set_option maxHeartbeats 25000
set_option maxRecDepth 3500

private def recordPhase {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {K b : ℕ}
    (P : Phase p K b) (peak : P.exec.History → ℕ) : Phase p K b :=
  ⟨recordPeak P.exec peak,P.output,P.work,P.quantum⟩

private theorem recordPhase_words {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {K b M : ℕ}
    (P : Phase p K b) (peak : P.exec.History → ℕ)
    (bound : ∀ h, peak h ≤ M) : WordsBound (recordPhase P peak).exec M :=
  bound

private def densePhase (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    Dense n (IntegerFairMain.densePolynomial.eval n*2^budgetBits n) (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro ws len bits
  let P := selectedDense n state held ws len bits
  have same : P.exec = (IntegerFairMain.dense n ws len bits).exec := by
    exact congrArg Phase.exec (congrFun (congrFun (congrFun (selectedDense_eq n state held) ws) len) bits)
  exact recordPhase P (fromSameHistory same (denseJournalPeak n ws))

private theorem densePhase_words (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    ∀ ws len bits, WordsBound ((densePhase n state held) ws len bits).exec (91*capacity n+12) := by
  intro ws len bits
  unfold densePhase
  apply recordPhase_words
  intro h
  exact dense_journal_peak n ws len bits _

private def lowPhase (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    Low n (IntegerMeasuredFairExecution.workPolynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro q hq l r fits len split small red
  let P := @selectedLow n state held q hq l r fits len split small red
  have equal := selectedLow_eq n state held
  have same : P.exec = (IntegerFairMain.low n q l r fits len split small red).exec := by
    rw [show P = _ from congrArg (fun phase : Low n _ _ => @phase q hq l r fits len split small red) equal]
  exact recordPhase P (fromSameHistory same (measuredJournalPeak n l r q (rad_le _)))

private theorem lowPhase_words (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    ∀ q [NeZero q] l r fits len split small red, WordsBound
      ((lowPhase n state held) q l r fits len split small red).exec (91*capacity n+12) := by
  intro q _ l r fits len split small red
  unfold lowPhase
  apply recordPhase_words
  intro h
  exact (measured_journal_peak n l r q fits len split small red _ _).trans (by omega)

def recordedIntegerPhase {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  let state := ConcreteAllocatorDense.setupState n
  let held := (ConcreteAllocatorDense.setup_live n).le
  originalWithWords a hp (lowPhase n state held) (densePhase n state held)
    (lowPhase_words n state held) (densePhase_words n state held)

def recordedInteger {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  (recordedIntegerPhase a hp).val.exec.retain (preprocessingCells n)

theorem recorded_integer_words {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    WordsBound (recordedInteger a hp) (preprocessingCells n+(91*capacity n+12)) := by
  intro history
  exact Nat.add_le_add_left ((recordedIntegerPhase a hp).property history) _

theorem recorded_integer_output {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (recordedInteger a hp).output = IntegerFairOriginal.run a hp := (recordedIntegerPhase a hp).val.output

end
end PESS.ConcreteAllocatorTrackedWorkspace
