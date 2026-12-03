module

public import PESS.QuantumNativeShift
public import PESS.QuantumPhaseBounds

@[expose] public section

/-!
# Native binary Fourier measurement in the actual output law

The decoded weights are defined directly from execution of the concrete
Hadamard/controlled-shift/native-QFT operation list. Their equality with the
previously analyzed finite phase kernel makes the measurement bound a
refinement theorem of this execution, not a separately assumed distribution.
-/

namespace PESS.QuantumNativeMeasurement

open scoped BigOperators
open QuantumAmplification QuantumHadamard QuantumShiftCircuit QuantumPhaseBounds

variable {q : ℕ} [NeZero q]

/-- Valid phase-estimation widths execute the emitted native modular-addition gates. -/
noncomputable def executionCircuit (m : ℕ) : List (QuantumPreparation.Unitary (ZMod q × ZMod (2 ^ m))) :=
  if hq : q ≤ 2 ^ m then QuantumNativeShift.nativePhaseCircuit q m hq else phaseCircuit q m

theorem executionCircuit_refines (m : ℕ) : executionCircuit (q := q) m = phaseCircuit q m := by
  unfold executionCircuit
  split_ifs with hq
  · exact QuantumNativeShift.nativePhaseCircuit_refines q m hq
  · rfl

theorem executionCircuit_native (m : ℕ) (hq : q ≤ 2 ^ m) :
    executionCircuit (q := q) m = QuantumNativeShift.nativePhaseCircuit q m hq := by
  simp [executionCircuit, hq]

noncomputable def decodedWeight (m : ℕ) (v : State (ZMod q)) (r : ZMod q) : ℝ :=
  ∑ y : ZMod (2 ^ m), if QuantumPhaseBounds.decode y = r then
    ∑ x : ZMod q, Complex.normSq (runCircuit (executionCircuit (q := q) m) (initialTime m v) (x, y))
  else 0

theorem decodedWeight_refines (m : ℕ) (v : State (ZMod q)) (r : ZMod q) :
    decodedWeight m v r = QuantumPhaseBounds.decodedWeight (M := 2 ^ m) v r := by
  simp only [decodedWeight, executionCircuit_refines, phaseCircuit_executes, QuantumPhaseBounds.decodedWeight, mass]

theorem decodedWeight_sum (m : ℕ) (v : State (ZMod q)) :
    (∑ r, decodedWeight m v r) = mass v := by
  simp_rw [decodedWeight_refines]
  exact QuantumPhaseBounds.decodedWeight_sum v

theorem decodedEvent_half (m : ℕ) (mark : ZMod q → Bool) (v : State (ZMod q))
    (hm : 2 * q ^ 2 ≤ 2 ^ m) :
    QuantumAmplification.markedMass mark (QuantumExcessExecution.inverseQFT v) / 2 ≤
      ∑ r, if mark r then decodedWeight m v r else 0 := by
  simp_rw [decodedWeight_refines]
  exact QuantumPhaseBounds.decodedEvent_half mark v hm

end PESS.QuantumNativeMeasurement
