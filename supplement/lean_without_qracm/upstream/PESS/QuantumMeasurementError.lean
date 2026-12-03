module

public import PESS.QuantumNativeMeasurement
public import PESS.QuantumApproximateExecution
public import PESS.QuantumMeasuredCollision

@[expose] public section

/-!
# Stability of the actual native Fourier measurement

Restricting to the valid flagged prefix is a contraction. Adding the zero
time register and executing the native phase-estimation circuit is an
isometry. Consequently every decoded event loses at most twice the input
state error, including all padding and failed-flag mass.
-/

namespace PESS.QuantumMeasurementError

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumPaddedExecution
open QuantumExcessExecution QuantumHadamard QuantumShiftCircuit QuantumPhaseBounds

variable {q R : ℕ} [NeZero q] [NeZero R]

noncomputable def extract (hqR : q ≤ R) (v : State (Fin R × Bool)) : State (ZMod q) :=
  fun r => v (prefixIndex hqR r, true)

theorem extract_mass (hqR : q ≤ R) (v : State (Fin R × Bool)) : mass (extract hqR v) ≤ mass v := by
  rw [← inverseQFT_mass]
  exact (output_mass_le_flag hqR v).trans (markedMass_le_mass paddedFlag v)

theorem extract_norm (hqR : q ≤ R) (v : State (Fin R × Bool)) :
    ‖vector (extract hqR v)‖ ≤ ‖vector v‖ := by
  have h := extract_mass hqR v
  rw [← vector_norm_sq, ← vector_norm_sq] at h
  nlinarith [norm_nonneg (vector (extract hqR v)), norm_nonneg (vector v)]

theorem extract_sub (hqR : q ≤ R) (u v : State (Fin R × Bool)) :
    extract hqR (u - v) = extract hqR u - extract hqR v := rfl

/-- The joint state is defined by the actual native execution list. -/
noncomputable def joint (m : ℕ) (v : State (ZMod q)) : State (ZMod q × ZMod (2 ^ m)) :=
  runCircuit (QuantumNativeMeasurement.executionCircuit m) (initialTime m v)

theorem initial_mass (m : ℕ) (v : State (ZMod q)) : mass (initialTime m v) = mass v := by
  simp [mass, initialTime, Fintype.sum_prod_type, apply_ite]

theorem initial_sub (m : ℕ) (u v : State (ZMod q)) :
    initialTime m (u - v) = initialTime m u - initialTime m v := by
  funext xt
  by_cases ht : xt.2 = 0 <;> simp [initialTime, ht]

theorem joint_mass (m : ℕ) (v : State (ZMod q)) : mass (joint m v) = mass v := by
  unfold joint
  rw [← combined_executes, Unitary.mass_preserved, initial_mass]

theorem joint_sub (m : ℕ) (u v : State (ZMod q)) : joint m (u - v) = joint m u - joint m v := by
  unfold joint
  rw [initial_sub, ← combined_executes, ← combined_executes, ← combined_executes]
  exact map_sub (combined _).toLinearEquiv _ _

theorem joint_norm (m : ℕ) (v : State (ZMod q)) : ‖vector (joint m v)‖ = ‖vector v‖ := by
  have h : ‖vector (joint m v)‖ ^ 2 = ‖vector v‖ ^ 2 := by
    rw [vector_norm_sq, vector_norm_sq, joint_mass]
  nlinarith [norm_nonneg (vector (joint m v)), norm_nonneg (vector v)]

/-- The abstractly decoded event is exactly a Born event on the physically executed joint register. -/
theorem decodedEvent_joint (m : ℕ) (mark : ZMod q → Bool) (v : State (ZMod q)) :
    decodedEvent (M := 2 ^ m) mark v = markedMass (fun xy => mark (decode xy.2)) (joint m v) := by
  have he : decodedEvent (M := 2 ^ m) mark v =
      ∑ y : ZMod (2 ^ m), if mark (decode y) then mass (QuantumFourierMeasurement.phaseOutput v y) else 0 := by
    unfold decodedEvent QuantumPhaseBounds.decodedWeight
    simp_rw [bool_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_eq_single (decode y)]
    · simp
    · intro r hr hne
      simp [Ne.symm hne]
    · simp
  rw [he]
  unfold markedMass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  unfold mass
  rw [bool_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [joint, QuantumNativeMeasurement.executionCircuit_refines, phaseCircuit_executes, mass]

/-- Every measured event is Lipschitz with constant two on subnormalized input states. -/
theorem decodedEvent_error (m : ℕ) (mark : ZMod q → Bool) (u v : State (ZMod q))
    (hu : mass u ≤ 1) (hv : mass v ≤ 1) :
    |decodedEvent (M := 2 ^ m) mark u - decodedEvent (M := 2 ^ m) mark v| ≤
      2 * ‖vector (u - v)‖ := by
  rw [decodedEvent_joint, decodedEvent_joint]
  have h := markedMass_error (fun xy => mark (decode xy.2)) (joint m u) (joint m v)
    (by rwa [joint_mass]) (by rwa [joint_mass])
  rw [← joint_sub, joint_norm] at h
  exact h

/-- Include flagged-prefix extraction in the final event error. -/
theorem extractedEvent_error (hqR : q ≤ R) (m : ℕ) (mark : ZMod q → Bool)
    (u v : State (Fin R × Bool)) (hu : mass u ≤ 1) (hv : mass v ≤ 1) :
    |decodedEvent (M := 2 ^ m) mark (extract hqR u) -
      decodedEvent (M := 2 ^ m) mark (extract hqR v)| ≤ 2 * ‖vector (u - v)‖ := by
  have h := decodedEvent_error m mark (extract hqR u) (extract hqR v)
    ((extract_mass hqR u).trans hu) ((extract_mass hqR v).trans hv)
  rw [← extract_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left (extract_norm hqR (u - v)) (by norm_num))

end PESS.QuantumMeasurementError
