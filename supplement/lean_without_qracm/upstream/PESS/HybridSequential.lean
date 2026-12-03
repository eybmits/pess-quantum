module

public import PESS.HybridExecution

@[expose] public section

/-! Sequential execution whose continuation depends on the measured result. -/

namespace PESS.HybridExecution.Execution

open DenseBin DenseAlgorithmLaw DenseAlgorithmTape

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def bind (e : HybridExecution.Execution A)
    (f : A → HybridExecution.Execution B) : HybridExecution.Execution B :=
  mixed e.flow.law (fun h => (f (e.flow.result h)).prepend (e.flow.trace h) (e.usage h))

theorem bind_output [DecidableEq A] [DecidableEq B]
    (e : HybridExecution.Execution A) (f : A → HybridExecution.Execution B) :
    (e.bind f).output = bindLaw e.output (fun a => (f a).output) := by
  simp only [bind, mixed_output, prepend_output]
  apply law_eq_of_expect
  intro g
  rw [bind_expect, bind_expect]
  exact (DenseAlgorithmExecution.Execution.output_expect e.flow
    (fun a => (f a).output.expect g)).symm

theorem bind_workBound (e : HybridExecution.Execution A)
    (f : A → HybridExecution.Execution B) (b c : ℝ)
    (he : e.WorkBound b) (hf : ∀a, (f a).WorkBound c) :
    (e.bind f).WorkBound (b + c) := by
  intro history
  change (((e.usage history.1).thenUse
    ((f (e.flow.result history.1)).usage history.2)).work : ℝ) ≤ _
  rw [HybridExecution.Usage.work_thenUse, Nat.cast_add]
  exact add_le_add (he history.1) (hf _ history.2)

theorem bind_space (e : HybridExecution.Execution A)
    (f : A → HybridExecution.Execution B) (bits records : ℕ)
    (he : e.SpaceBound bits records) (hf : ∀a, (f a).SpaceBound bits records) :
    (e.bind f).SpaceBound bits records := by
  intro history
  exact HybridExecution.Usage.thenUse_space _ _ _ _ (he history.1) (hf _ history.2)

end PESS.HybridExecution.Execution
