module

public import PESS.QuantumPreparation
public import PESS.QuantumError
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The physical Euclidean metric on the executed finite state vectors

This bridge identifies the exact Born-mass semantics with Mathlib's L2
norm. Unitary preservation and event-projection contraction are then
available for the already proved hybrid-error theorem on actual execution.
-/

namespace PESS.QuantumStateMetric

open scoped BigOperators
open QuantumAmplification QuantumPreparation

variable {X : Type*} [Fintype X]

noncomputable def vector (v : State X) : EuclideanSpace ℂ X := WithLp.toLp 2 v

theorem vector_norm_sq (v : State X) : ‖vector v‖ ^ 2 = mass v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vector, PiLp.toLp_apply, mass, Complex.normSq_eq_norm_sq]

omit [Fintype X] in
theorem vector_sub (u v : State X) : vector (u - v) = vector u - vector v := rfl

omit [Fintype X] in
theorem vector_eq (v : EuclideanSpace ℂ X) : vector (fun x => v x) = v := rfl

noncomputable def applyUnitary (U : Unitary X) (v : EuclideanSpace ℂ X) : EuclideanSpace ℂ X :=
  vector (U (fun x => v x))

theorem applyUnitary_norm (U : Unitary X) (v : EuclideanSpace ℂ X) :
    ‖applyUnitary U v‖ = ‖v‖ := by
  have hs : ‖applyUnitary U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [applyUnitary, vector_norm_sq, U.mass_preserved, ← vector_norm_sq, vector_eq]
  nlinarith [norm_nonneg (applyUnitary U v), norm_nonneg v]

theorem applyUnitary_distance (U : Unitary X) (u v : EuclideanSpace ℂ X) :
    ‖applyUnitary U u - applyUnitary U v‖ = ‖u - v‖ := by
  have he : applyUnitary U u - applyUnitary U v = applyUnitary U (u - v) := by
    change vector (U (fun x => u x)) - vector (U (fun x => v x)) = _
    rw [← vector_sub]
    congr 1
    exact (map_sub U.toLinearEquiv _ _).symm
  rw [he, applyUnitary_norm]

noncomputable def project (mark : X → Bool) (v : EuclideanSpace ℂ X) : EuclideanSpace ℂ X :=
  vector (fun x => if mark x then v x else 0)

theorem project_norm_sq (mark : X → Bool) (v : EuclideanSpace ℂ X) :
    ‖project mark v‖ ^ 2 = markedMass mark (fun x => v x) := by
  rw [project, vector_norm_sq]
  unfold mass markedMass
  apply Finset.sum_congr rfl
  intro x hx
  cases hm : mark x <;> simp [hm]

theorem project_norm_le (mark : X → Bool) (v : EuclideanSpace ℂ X) :
    ‖project mark v‖ ≤ ‖v‖ := by
  have hs : ‖project mark v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [project_norm_sq, ← vector_eq v, vector_norm_sq]
    exact markedMass_le_mass mark _
  nlinarith [norm_nonneg (project mark v), norm_nonneg v]

omit [Fintype X] in
theorem project_sub (mark : X → Bool) (u v : EuclideanSpace ℂ X) :
    project mark (u - v) = project mark u - project mark v := by
  unfold project
  rw [← vector_sub]
  congr 1
  funext x
  cases hm : mark x <;> simp [hm]

/-- A directly instantiated Born-event error bound for the actual state representation. -/
theorem markedMass_error (mark : X → Bool) (u v : State X)
    (hu : mass u ≤ 1) (hv : mass v ≤ 1) :
    |markedMass mark u - markedMass mark v| ≤ 2 * ‖vector (u - v)‖ := by
  have hnu : ‖vector u‖ ≤ 1 := by
    rw [← vector_norm_sq] at hu
    nlinarith [norm_nonneg (vector u)]
  have hnv : ‖vector v‖ ≤ 1 := by
    rw [← vector_norm_sq] at hv
    nlinarith [norm_nonneg (vector v)]
  have hpu := (project_norm_le mark (vector u)).trans hnu
  have hpv := (project_norm_le mark (vector v)).trans hnv
  have h := QuantumError.squared_norm_error hpu hpv
  rw [project_norm_sq, project_norm_sq, ← project_sub] at h
  have hp := project_norm_le mark (vector u - vector v)
  have he : ‖vector u - vector v‖ = ‖vector (u - v)‖ := by rw [vector_sub]
  change |markedMass mark u - markedMass mark v| ≤ _ at h
  nlinarith

end PESS.QuantumStateMetric
