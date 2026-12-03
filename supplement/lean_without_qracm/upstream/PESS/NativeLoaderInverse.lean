module

public import PESS.NativeLoaderState
public import PESS.AngleCircuitInverse

@[expose] public section

/-!
# The literal native loader inverse

Arithmetic computation and uncomputation use the same verified emitted
circuits. Rotation words are reversed and their angles negated gate by gate.
The resulting physical program realizes the inverse numerical loader on
the clean subspace, exactly and with no remaining work-register garbage.
-/

namespace PESS.NativeLoaderInverse

open QuantumAmplification QuantumPreparation QuantumAngleCircuit QuantumAngleEncoding
open QuantumAngleWorkspace NativeLoaderState AngleCircuitInverse

variable {m q R : ℕ}

/-- The native compute/inverse-rotation/uncompute block. -/
noncomputable def inverseRunAngle (p B : ℕ) (axis beta : Bool) (d : Fin m → ℕ)
    (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    State (Fin R × (Word (width p) × Bool)) :=
  logicalAction p B beta d a
    (executeWithIndex (inverseCode (angleCode p axis)) (logicalAction p B beta d a v))

theorem inverseRunAngle_runAngle [NeZero q] (p B : ℕ) (hB : 0 < B)
    (axis beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    inverseRunAngle p B axis beta d a (NativeLoaderState.runAngle p B axis beta d a v) = v := by
  simp only [inverseRunAngle, NativeLoaderState.runAngle, logicalAction_correct p B hB,
    computeState_inverse, executeWithIndex_inverse]

theorem runAngle_inverseRunAngle [NeZero q] (p B : ℕ) (hB : 0 < B)
    (axis beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    NativeLoaderState.runAngle p B axis beta d a (inverseRunAngle p B axis beta d a v) = v := by
  simp only [inverseRunAngle, NativeLoaderState.runAngle, logicalAction_correct p B hB,
    computeState_inverse, executeWithIndex_inverse_right]

/-- Reverse the complete three-rotation loader. The outer alpha blocks are
identical, so reversing their order retains the alpha/beta/alpha pattern. -/
noncomputable def inverseRunLoader (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    State (Fin R × (Word (width p) × Bool)) :=
  inverseRunAngle p B false false d a
    (inverseRunAngle p B true true d a (inverseRunAngle p B false false d a v))

theorem inverseRunLoader_runLoader [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    inverseRunLoader p B d a (NativeLoaderState.runLoader p B d a v) = v := by
  simp only [inverseRunLoader, NativeLoaderState.runLoader, inverseRunAngle_runAngle p B hB]

theorem runLoader_inverseRunLoader [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (Word (width p) × Bool))) :
    NativeLoaderState.runLoader p B d a (inverseRunLoader p B d a v) = v := by
  simp only [inverseRunLoader, NativeLoaderState.runLoader, runAngle_inverseRunAngle p B hB]

/-- The physically implemented inverse refines the inverse unitary used by
amplitude amplification, with the angle and arithmetic registers restored. -/
theorem inverseRunLoader_zero [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (v : State (Fin R × Bool)) :
    inverseRunLoader p B d a (zeroAngle v) =
      zeroAngle ((QuantumNumericLoader.unitary p (NumericClipping.padded p B d a)).inverse v) := by
  have h := inverseRunLoader_runLoader p B hB d a
    (zeroAngle ((QuantumNumericLoader.unitary p (NumericClipping.padded p B d a)).inverse v))
  rw [NativeLoaderState.runLoader_zero p B hB, Unitary.apply_inverse] at h
  exact h

/-- Inverting the three literal rotation lists preserves their exact count. -/
theorem inverse_rotation_gate_count (p : ℕ) :
    (inverseCode (angleCode p false)).length + (inverseCode (angleCode p true)).length +
      (inverseCode (angleCode p false)).length = 24 * p + 123 := by
  simp only [inverseCode_length]
  exact QuantumAngleWorkspace.loader_rotation_gate_count p

end PESS.NativeLoaderInverse
