module

public import PESS.QuantumCleanCircuit
public import QuantumAlg.Components.Gates.Construction
public import QuantumAlg.Core.Base.Gate.Placement.Diagonal
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Base.Gate.Placement.Diagonal
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Layout.Signature
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.State.Normalized
import all QuantumAlg.Core.Base.Gate.Unitary
import all QuantumAlg.Util.FinPow.BinaryBasis

@[expose] public section

open scoped BigOperators

namespace PESS.NativePhaseGate

open QuantumAlg QuantumAmplification QuantumCleanCircuit

set_option maxHeartbeats 1500000

abbrev Circuit (w : ℕ) :=
  UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical w).toQuantum

/-- The actual circuit matrix in the literal little-endian word labels. -/
noncomputable def binaryMatrix {w : ℕ} (c : Circuit w) :
    Matrix (BooleanCompiler.State w) (BooleanCompiler.State w) ℂ :=
  (c.matrix OracleModel.emptyInterpretation).val.submatrix
    (QubitLayout.canonical w).basisEquiv.symm (QubitLayout.canonical w).basisEquiv.symm

noncomputable def binaryApply {w : ℕ} (c : Circuit w) (v : State (BooleanCompiler.State w)) :
    State (BooleanCompiler.State w) := Matrix.mulVec (binaryMatrix c) v

theorem binaryMatrix_seq {w : ℕ} (c d : Circuit w) :
    binaryMatrix (c.seq d) = binaryMatrix d * binaryMatrix c := by
  unfold binaryMatrix
  rw [UnitaryCircuit.seq_matrix]
  exact (Matrix.submatrix_mul_equiv _ _ _ (QubitLayout.canonical w).basisEquiv.symm _).symm

theorem binaryApply_seq {w : ℕ} (c d : Circuit w) (v : State (BooleanCompiler.State w)) :
    binaryApply (c.seq d) v = binaryApply d (binaryApply c v) := by
  unfold binaryApply
  rw [binaryMatrix_seq, Matrix.mulVec_mulVec]

/-- Basis execution fixes every matrix entry of a literal native Boolean word. -/
theorem nativeProgram_entry {w : ℕ} (code : List (BooleanCompiler.Gate w))
    (x y : BooleanCompiler.State w) :
    binaryMatrix (BooleanCompiler.nativeProgram code) y x =
      if y = BooleanCompiler.stepList code x then 1 else 0 := by
  have h := congrArg (fun s : NormalizedVector (QubitLayout.canonical w).toQuantum.register =>
    s ((QubitLayout.canonical w).basisEquiv.symm y)) (BooleanCompiler.nativeProgram_action code x)
  change ((BooleanCompiler.nativeProgram code).matrix OracleModel.emptyInterpretation).applyVec
    (NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm x)).vec
      ((QubitLayout.canonical w).basisEquiv.symm y) = _ at h
  simp only [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket,
    NormalizedVector.ket_apply, Equiv.apply_eq_iff_eq] at h
  exact h

/-- The previously proved basis semantics is the actual matrix action on all
amplitudes, with no additional realization hypothesis. -/
theorem nativeProgram_apply {w : ℕ} (code : List (BooleanCompiler.Gate w))
    (v : State (BooleanCompiler.State w)) :
    binaryApply (BooleanCompiler.nativeProgram code) v = nativeState code v := by
  funext y
  simp only [binaryApply, Matrix.mulVec, dotProduct, nativeProgram_entry]
  have he (x : BooleanCompiler.State w) : y = BooleanCompiler.stepList code x ↔
      x = (classicalEquiv code).symm y := by
    change y = classicalEquiv code x ↔ _
    constructor
    · intro h
      exact ((classicalEquiv code).eq_symm_apply).mpr h.symm
    · intro h
      rw [h, Equiv.apply_symm_apply]
  simp_rw [he]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- The explicit Pauli-Z matrix, certified unitary. -/
noncomputable def zOperator : UnitaryOperator (Qubits 1) :=
  UnitaryOperator.ofMatrix
    (!![(1 : ℂ), 0; 0, -1] : HilbertOperator (Qubits 1)) (by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply])

/-- A single Pauli-Z gate at a specified physical bit. -/
noncomputable def zCircuit {w : ℕ} (i : Fin w) : Circuit w :=
  Gate.singleQubitAt (QubitLayout.canonical w).toQuantum .empty zOperator (BooleanCompiler.wire i) rfl

private theorem zOperator_diagonal :
    (zOperator : HilbertOperator (Qubits 1)) =
      Matrix.diagonal (fun bit => if bit = 0 then 1 else -1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem zToken_diagonal :
    ((AlgorithmGate.model.operator (.singleQubit zOperator)).val :
      HilbertOperator (QuantumSignature.qubits 1).register) =
      Matrix.diagonal (fun basis => if QuantumSignature.qubitsIndexEquiv 1 basis = 0 then 1 else -1) := by
  ext row column
  change (zOperator : HilbertOperator (Qubits 1))
    (QuantumSignature.qubitsIndexEquiv 1 row) (QuantumSignature.qubitsIndexEquiv 1 column) = _
  rw [zOperator_diagonal]
  simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]

private theorem zCircuit_diagonal {w : ℕ} (i : Fin w) :
    ((zCircuit i).matrix OracleModel.emptyInterpretation).val =
      Matrix.diagonal (fun basis => if basis (BooleanCompiler.wire i) = 0 then 1 else -1) := by
  let application := Gate.singleQubitApplication (QubitLayout.canonical w).toQuantum
    zOperator (BooleanCompiler.wire i) rfl
  have selected (basis : (QubitLayout.canonical w).toQuantum.Basis) :
      QuantumSignature.qubitsIndexEquiv 1 (application.basisEquiv basis).1 =
        basis (BooleanCompiler.wire i) := by
    have coordinates : (application.basisEquiv basis).1 = fun _ => basis (BooleanCompiler.wire i) := by
      funext index
      fin_cases index
      apply Fin.ext
      rfl
    rw [coordinates]
    generalize basis (BooleanCompiler.wire i) = bit
    fin_cases bit <;> rfl
  have actual := application.application_operator_diagonal
    (fun basis => if QuantumSignature.qubitsIndexEquiv 1 basis = 0 then 1 else -1) zToken_diagonal
  refine actual.trans ?_
  apply congrArg Matrix.diagonal
  funext basis
  rw [selected]
  rfl

private theorem decoded_read {w : ℕ} (i : Fin w) (x : BooleanCompiler.State w) :
    (QubitLayout.canonical w).basisEquiv.symm x (BooleanCompiler.wire i) =
      finTwoEquiv.symm (BooleanCompiler.read i x) := by
  change (BinaryBasis.bigEndianEquiv w).symm x (BooleanCompiler.wire i) = _
  rw [BinaryBasis.bigEndianEquiv_symm_value]
  have hi : (BooleanCompiler.wire i).rev.val = i.val := by
    simp only [BooleanCompiler.wire, WireAddress.littleEndianWire, WireAddress.bitIndex, Fin.val_rev]
    omega
  rw [hi]
  rfl

theorem zCircuit_binaryMatrix {w : ℕ} (i : Fin w) :
    binaryMatrix (zCircuit i) = Matrix.diagonal
      (fun x => if BooleanCompiler.read i x then (-1 : ℂ) else 1) := by
  ext x y
  simp only [binaryMatrix, Matrix.submatrix_apply, zCircuit_diagonal, Matrix.diagonal_apply,
    Equiv.apply_eq_iff_eq]
  have hz : ((QubitLayout.canonical w).basisEquiv.symm x (BooleanCompiler.wire i) = 0) ↔
      BooleanCompiler.read i x = false := by
    rw [decoded_read i x]
    change (finTwoEquiv.symm (BooleanCompiler.read i x) = (0 : Fin 2)) ↔ _
    cases BooleanCompiler.read i x <;> norm_num [finTwoEquiv]
  simp only [hz]
  cases h : BooleanCompiler.read i x <;> simp [h]

def zState {w : ℕ} (i : Fin w) (v : State (BooleanCompiler.State w)) :
    State (BooleanCompiler.State w) := fun x => if BooleanCompiler.read i x then -v x else v x

theorem zCircuit_apply {w : ℕ} (i : Fin w) (v : State (BooleanCompiler.State w)) :
    binaryApply (zCircuit i) v = zState i v := by
  unfold binaryApply
  rw [zCircuit_binaryMatrix]
  funext x
  simp only [Matrix.mulVec_diagonal, zState]
  cases BooleanCompiler.read i x <;> simp

theorem zCircuit_events {w : ℕ} (i : Fin w) : (zCircuit i).eventCost.card = 1 := by
  rw [zCircuit, Gate.singleQubitAt_eventCost]
  rfl

/-- Compute a predicate, apply one addressed phase, and reverse the exact
same native gate list. -/
noncomputable def kickbackCircuit {w : ℕ} (code : List (BooleanCompiler.Gate w)) (i : Fin w) : Circuit w :=
  ((BooleanCompiler.nativeProgram code).seq (zCircuit i)).seq (BooleanCompiler.nativeProgram code.reverse)

theorem kickbackCircuit_events {w : ℕ} (code : List (BooleanCompiler.Gate w)) (i : Fin w) :
    (kickbackCircuit code i).eventCost.card = 2 * code.length + 1 := by
  simp only [kickbackCircuit, UnitaryCircuit.seq_eventCost, Multiset.card_add,
    BooleanCompiler.nativeProgram_events, zCircuit_events, List.length_reverse]
  omega

private theorem nativeState_reverse {w : ℕ} (code : List (BooleanCompiler.Gate w))
    (v : State (BooleanCompiler.State w)) :
    nativeState code.reverse v = permutationState (classicalEquiv code).symm v := by
  funext x
  simp only [nativeState, permutationState, classicalEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_symm, List.reverse_reverse]
  rfl

/-- A proved predicate bit on every encoded label determines the actual
compute/phase/uncompute matrix on arbitrary clean quantum inputs. -/
theorem kickback_refinement {A : Type*} [Fintype A] {w : ℕ}
    (code : List (BooleanCompiler.Gate w)) (i : Fin w)
    (e : A → BooleanCompiler.State w) (he : Function.Injective e)
    (mark : A → Bool)
    (predicate : ∀x, BooleanCompiler.read i (BooleanCompiler.stepList code (e x)) = mark x)
    (v : State A) :
    binaryApply (kickbackCircuit code i) (embedState e v) =
      embedState e (phaseFlip mark v) := by
  classical
  simp only [kickbackCircuit, binaryApply_seq, nativeProgram_apply, zCircuit_apply, nativeState_reverse]
  funext y
  simp only [permutationState, nativeState, zState, Equiv.symm_symm, Equiv.symm_apply_apply]
  change (if BooleanCompiler.read i (classicalEquiv code y) then
      -(embedState e v) y else (embedState e v) y) = _
  by_cases h : ∃x, e x = y
  · obtain ⟨x, rfl⟩ := h
    change (if BooleanCompiler.read i (BooleanCompiler.stepList code (e x)) then
      -(embedState e v) (e x) else (embedState e v) (e x)) = _
    rw [predicate, embedState_apply _ he, embedState_apply _ he]
    rfl
  · have hy : ∀x, e x ≠ y := by simpa using h
    rw [embedState_outside e v y hy, embedState_outside e (phaseFlip mark v) y hy]
    split <;> simp

end PESS.NativePhaseGate
