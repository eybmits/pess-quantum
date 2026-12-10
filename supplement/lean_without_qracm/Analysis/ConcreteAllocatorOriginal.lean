import Analysis.ConcreteAllocatorExecution
import Analysis.ConcreteAllocatorBudget
import ModularWorstCase

/-! Invoke the arena-backed dictionary interpretations from the original
integer and signed modular input APIs. -/
namespace PESS.ConcreteAllocatorExecution
open IntegerHeadlineBudget IntegerWordArena IntegerFairComposition DenseBin DenseAlgorithmLaw
open HybridExecution IntegerStructure IntegerWorstCaseRun ModularWorkBudget IntegerPhaseMemory
open IntegerHeadlineThreshold IntegerRunResources PaperModular

noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private def replace {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {k b : ℕ}
    (P : Phase p k b) (exec : Execution (Option A)) (eq : exec = P.exec) : Phase p k b :=
  ⟨exec, by rw [eq]; exact P.output, by rw [eq]; exact P.work, by rw [eq]; exact P.quantum⟩

private theorem replace_eq {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)} {k b : ℕ}
    (P : Phase p k b) (exec : Execution (Option A)) (eq : exec = P.exec) : replace P exec eq = P := by
  cases P
  subst exec
  rfl

private def dense (n : ℕ) (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (packed : Bool := false) :
    Dense n (IntegerFairMain.densePolynomial.eval n*2^budgetBits n) (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro ws len bits
  refine replace (IntegerFairMain.dense n ws len bits)
    ((denseRun n ws state retained len bits packed).prepend [] {classicalOps := (IntegerDrawCount.counted n ws).2}) ?_
  rw [denseRun_eq n ws state retained len bits packed]
  rfl

private theorem dense_eq (n : ℕ) (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (packed : Bool) :
    dense n state retained packed = IntegerFairMain.dense n := by
  funext ws len bits
  apply replace_eq

private def low (n : ℕ) (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (packed : Bool := false) :
    Low n (IntegerMeasuredFairExecution.workPolynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro q _ l r fits len split small red
  refine replace (IntegerFairMain.low n q l r fits len split small red)
    (lowRun n l r q state retained fits len split small red (rad_le _) (2^block n (l++r).length) packed) ?_
  rw [lowRun_eq n l r q state retained fits len split small red (rad_le _) _ packed]
  rfl

private theorem low_eq (n : ℕ) (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (packed : Bool) :
    low n state retained packed = IntegerFairMain.low n := by
  funext q _ l r fits len split small red
  apply replace_eq

/-- The selected original integer branches use a dictionary arena with the
same retained prefix. The per-history model charges are preserved. -/
def integer {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (packed : Bool := false) :=
  let state := ConcreteAllocatorDense.setupState n
  have live : state.live ≤ preprocessingCells n := (ConcreteAllocatorDense.setup_live n).le
  (original a hp (low n state live packed) (dense n state live packed)).exec

theorem integer_eq {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (packed : Bool := false) :
    integer a hp packed = IntegerFairMain.run a hp := by
  simp only [integer, low_eq, dense_eq, IntegerFairMain.run]

private def modularLow (v : ℕ) (state : ConcreteAllocator.State v) (retained : state.live ≤ preprocessingCells v)
    (packed : Bool) :
    Low v (ModularLowWork.polynomial.eval v*2^budgetBits v) (IntegerQuantumRun.bitPolynomial.eval v) := by
  intro q _ l r fits len split small red
  refine replace (ModularLowWork.phase v q l r fits len split small red)
    (((low v state retained packed q l r fits len split small red).exec).prepend []
      {classicalOps := ModularLowWork.preparation v l r q}) ?_
  rw [low_eq]
  rfl

private theorem modularLow_eq (v : ℕ) (state : ConcreteAllocator.State v) (retained : state.live ≤ preprocessingCells v)
    (packed : Bool) :
    modularLow v state retained packed = ModularLowWork.phase v := by
  funext q _ l r fits len split small red
  apply replace_eq

private def modularDense (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (fit : q<2^ws.length) (red : ∀ x∈ws,x<q) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (packed : Bool) :
    Phase (IntegerFairOriginal.high n q ws) (ModularDenseWork.polynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) :=
  ModularDenseWork.phase n q ws len fit red (dense n state retained packed)

private theorem modularDense_eq (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (fit : q<2^ws.length) (red : ∀ x∈ws,x<q) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (packed : Bool) :
    modularDense n q ws len fit red state retained packed = ModularDenseWork.phase n q ws len fit red := by
  simp only [modularDense, dense_eq]

/-- The signed modular input follows the exact same prefix preparation and
stopping rule, with an arena based at the ambient dimension of the modulus. -/
def modular {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) (packed : Bool := false) :
    Execution (Option (ModularWorstCase.Pair n)) :=
  let v := ambient (prefixLength q)
  let state := ConcreteAllocatorDense.setupState v
  have live : state.live ≤ preprocessingCells v := (ConcreteAllocatorDense.setup_live v).le
  ModularWorstCase.runWith q a hp (modularLow v state live packed) (fun q' ws len fit red =>
    modularDense v q' ws len fit red state live packed)

theorem modular_eq {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) (packed : Bool := false) :
    modular q a hp packed = ModularWorstCase.run q a hp := by
  simp only [modular, modularLow_eq, modularDense_eq]
  rfl

/-- The selected packed dense phase as a reusable execution. -/
def selectedDense (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :=
  dense n state held true

theorem selectedDense_eq (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    selectedDense n state held = IntegerFairMain.dense n :=
  dense_eq n state held true

/-- The selected packed measured phase as a reusable execution. -/
def selectedLow (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :=
  low n state held true

theorem selectedLow_eq (n : ℕ) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    selectedLow n state held = IntegerFairMain.low n :=
  low_eq n state held true

/-- The selected measured phase after signed-input prefix preparation. -/
def selectedModularLow (v : ℕ) (state : ConcreteAllocator.State v) (held : state.live ≤ preprocessingCells v) :=
  modularLow v state held true

theorem selectedModularLow_eq (v : ℕ) (state : ConcreteAllocator.State v) (held : state.live ≤ preprocessingCells v) :
    selectedModularLow v state held = ModularLowWork.phase v :=
  modularLow_eq v state held true

/-- The selected packed dense fallback for a signed input. -/
def selectedModularDense (n q : ℕ) (ws : List ℕ) (len : ws.length≤n) (fit : q<2^ws.length)
    (red : ∀ x∈ws,x<q) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :=
  modularDense n q ws len fit red state held true

theorem selectedModularDense_eq (n q : ℕ) (ws : List ℕ) (len : ws.length≤n) (fit : q<2^ws.length)
    (red : ∀ x∈ws,x<q) (state : ConcreteAllocator.State n) (held : state.live ≤ preprocessingCells n) :
    selectedModularDense n q ws len fit red state held = ModularDenseWork.phase n q ws len fit red :=
  modularDense_eq n q ws len fit red state held true

end
end PESS.ConcreteAllocatorExecution
