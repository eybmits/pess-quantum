module

public import PESS.NativeHadamard
public import PESS.NativeZeroReflection
public import PESS.SearchReindex

@[expose] public section

/-!
# Native uniform preparation and diffusion for every padded search

The search index and its two tag bits are an explicit concatenated binary
register. Preparation uses one actual Hadamard per bit. Diffusion executes
that circuit, the native zero reflection, and the same Hadamard circuit in
reverse. Its action agrees on all states with the analyzed reflection.
-/

namespace PESS.NativeSearchReflection

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumSourceCircuit
open SearchExecution

variable (X : Type*) [Fintype X]

instance searchDimension_neZero : NeZero (searchDimension X) :=
  ⟨(QuantumPaddedExecution.sourceDimension_pos (Fintype.card X)).ne'⟩

def bits : ℕ := indexBits (Fintype.card X) + 2

theorem dimension : 2 ^ bits X = searchDimension X * 4 := by
  rw [bits, pow_add, indexBits_dimension]
  rfl

def basisEquiv : SearchBasis X ≃ Fin (2 ^ bits X) :=
  finProdFinEquiv.trans (finCongr (dimension X).symm)

theorem basisEquiv_zero : basisEquiv X (0, 0) = 0 := by
  apply Fin.ext
  simp [basisEquiv, finProdFinEquiv]

noncomputable def uniform : Unitary (SearchBasis X) :=
  reindex (basisEquiv X).symm (uniformUnitary (bits X))

noncomputable def prepare (v : State (SearchBasis X)) : State (SearchBasis X) :=
  fun x => NativePhaseGate.binaryApply (NativeHadamard.circuit (bits X))
    (fun y => v ((basisEquiv X).symm y)) (basisEquiv X x)

theorem prepare_correct (v : State (SearchBasis X)) : prepare X v = uniform X v := by
  funext x
  rw [prepare, NativeHadamard.executes]
  rfl

theorem prepare_inverse (v : State (SearchBasis X)) : prepare X v = (uniform X).inverse v := by
  funext x
  rw [prepare, NativeHadamard.executes_inverse]
  rfl

theorem uniform_zero : uniform X (ket (0, 0)) = (uniformSource : State (SearchBasis X)) := by
  have hk : (fun y => ket (0, 0) ((basisEquiv X).symm y)) = ket (0 : Fin (2 ^ bits X)) := by
    funext y
    have hz : (basisEquiv X).symm y = (0, 0) ↔ y = 0 := by
      constructor
      · intro h
        have hh := congrArg (basisEquiv X) h
        simpa only [Equiv.apply_symm_apply, basisEquiv_zero] using hh
      · rintro rfl
        exact (basisEquiv X).symm_apply_eq.mpr (basisEquiv_zero X).symm
    simp only [ket, hz]
  funext x
  change uniformUnitary (bits X) (fun y => ket (0, 0) ((basisEquiv X).symm y)) (basisEquiv X x) = _
  rw [hk, uniformUnitary_zero]
  change (Real.sqrt (2 ^ bits X : ℕ) : ℂ)⁻¹ = uniformSource x
  rw [dimension]
  simp only [uniformSource, Nat.cast_mul, Nat.cast_ofNat, one_div, mul_comm]

noncomputable def zero (v : State (SearchBasis X)) : State (SearchBasis X) :=
  fun x => NativeZeroReflection.run (bits X)
    (fun y => if y.2 then 0 else v ((basisEquiv X).symm y.1)) (basisEquiv X x, false)

theorem zero_correct (v : State (SearchBasis X)) : zero X v = zeroPhase (0, 0) v := by
  funext x
  have hz : basisEquiv X x = 0 ↔ x = (0, 0) := by
    rw [← basisEquiv_zero X, (basisEquiv X).injective.eq_iff]
  simp only [zero, NativeZeroReflection.run_correct, zeroPhase, Prod.mk.injEq,
    and_true, hz, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]

noncomputable def reflection (v : State (SearchBasis X)) : State (SearchBasis X) :=
  prepare X (zero X (prepare X v))

theorem reflection_correct (v : State (SearchBasis X)) :
    reflection X v = sourceReflect uniformSource v := by
  rw [reflection, prepare_correct, zero_correct, prepare_inverse]
  rw [reflection_from_preparation, uniform_zero]

noncomputable def initial : State (SearchBasis X) := prepare X (ket (0, 0))

theorem initial_correct : initial X = (uniformSource : State (SearchBasis X)) := by
  rw [initial, prepare_correct, uniform_zero]

noncomputable def reflectionEvents : ℕ :=
  2 * (NativeHadamard.circuit (bits X)).eventCost.card +
    (NativeZeroReflection.circuit (bits X)).eventCost.card

def activeBits : ℕ := max (bits X) (NativeZeroReflection.physicalBits (bits X))

theorem preparationEvents : (NativeHadamard.circuit (bits X)).eventCost.card = bits X :=
  NativeHadamard.circuit_events _

theorem reflectionEvents_bound : reflectionEvents X ≤ 150 * (bits X + 1) + 30 := by
  have hz := NativeZeroReflection.circuit_event_bound (bits X)
  rw [reflectionEvents, NativeHadamard.circuit_events]
  omega

theorem activeBits_bound : activeBits X ≤ 16 * (bits X + 1) + 4 := by
  apply max_le
  · omega
  · exact NativeZeroReflection.physicalBits_bound _

end PESS.NativeSearchReflection
