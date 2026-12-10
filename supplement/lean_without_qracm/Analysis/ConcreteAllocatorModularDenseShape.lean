import Analysis.ConcreteAllocatorReachRAM

/-! The counted signed fallback uses exactly the packed dense history
after padding, despite the cast between its two output-law descriptions. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition DenseBin DenseAlgorithmLaw
open IntegerHeadlineBudget IntegerRunResources Polynomial

noncomputable section
open Classical
set_option maxHeartbeats 65000
attribute [local irreducible] ModularDenseWork.polynomial IntegerFairMain.densePolynomial
  IntegerQuantumRun.bitPolynomial
set_option maxRecDepth 8000

private theorem cast_phase_exec {A : Type} [Fintype A] [DecidableEq A] {p q : Law (Option A)}
    {K b : ℕ} (same : p = q) (P : Phase p K b) :
    (Eq.mpr (congrArg (fun r => Phase r K b) same.symm) P).exec = P.exec := by
  subst q
  rfl

theorem modular_dense_shape (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (fit : q<2^ws.length) (red : ∀ x∈ws,x<q)
    (hl : (PaddedDense.padded ws q).length≤maxLen n)
    (hb : (PaddedDense.padded ws q).sum.size≤maxLen n) :
    let E := (IntegerFairMain.dense n (PaddedDense.padded ws q) hl hb).exec
    (ModularDenseWork.phase n q ws len fit red).exec =
      (E.mapped (fun x => (ModularDenseWorkIO.decode ws q x).1)).prepend []
        {classicalOps := ModularDenseWork.extra n q ws} := by
  let z := PaddedDense.padded ws q
  let d := fun o => (ModularDenseWorkIO.decode ws q o).1
  let P := (IntegerFairMain.dense n z hl hb).post d
  have law : mapLaw (IntegerDenseFairRun.run n z) d = IntegerFairOriginal.high n q ws := by
    unfold IntegerFairOriginal.high ModularBranchLaw.push
    apply congrArg (mapLaw (IntegerDenseFairRun.run n z))
    exact funext (ModularDenseWorkIO.decode_value ws q)
  have transport := cast_phase_exec law P
  change (((Eq.mpr (congrArg (fun p => Phase p _ _) law.symm) P).exec).prepend []
    {classicalOps := ModularDenseWork.extra n q ws}) = P.exec.prepend [] _
  rw [transport]

end
end PESS.ConcreteAllocatorTrackedWorkspace
