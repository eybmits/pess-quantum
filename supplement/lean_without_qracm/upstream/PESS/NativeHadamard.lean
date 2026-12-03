module

public import PESS.NativePhaseGate
public import PESS.QuantumHadamard
import all PESS.QuantumHadamard
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Layout.Signature
public import QuantumAlg.Primitives.QFT.Lowering.Resources
import all QuantumAlg.Primitives.QFT.Source
import all QuantumAlg.Primitives.QFT.Source.Matrix
import all QuantumAlg.Primitives.QFT.Source.BinaryEntries
import all QuantumAlg.Primitives.QFT.Lowering.Resources
import all QuantumAlg.Primitives.QFT.Primitive
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Components.Kets
import all QuantumAlg.Util.FinPow.BitReverse

@[expose] public section

namespace PESS.NativeHadamard

open scoped BigOperators
open QuantumAlg QuantumAmplification QuantumFourierTransform

set_option maxHeartbeats 1500000

/-- One addressed Hadamard per actual physical qubit. The recursive tail is
placed on the remaining wires, and no ancilla or oracle is introduced. -/
noncomputable def source : (n : ℕ) →
    UnitaryCircuit FourierGate.model .empty (QFTPrimitive.layout n)
  | 0 => UnitaryCircuit.identity FourierGate.model .empty (QFTPrimitive.layout 0)
  | n + 1 => (Source.tailLayer .empty n (source n)).seq (Source.leadingHadamard .empty n)

/-- The certified native lowering replaces each source H by one literal
single-qubit H instruction of the execution model. -/
noncomputable def circuit (n : ℕ) : NativePhaseGate.Circuit n :=
  Lowering.lower .empty (source n)

noncomputable def sourceApply (n : ℕ) (v : State (Fin (2 ^ n))) : State (Fin (2 ^ n)) :=
  Matrix.mulVec (Source.onBinaryLabels (source n) OracleModel.emptyInterpretation).val v

private theorem wireIndex_succ (n : ℕ) (b : Bool) (x : QuantumHadamard.Register n) :
    QuantumHadamard.wireIndex (n + 1) (b, x) =
      qftPairEquiv n (finTwoEquiv.symm b, QuantumHadamard.wireIndex n x) := by
  apply Fin.ext
  rfl

private theorem leading_apply (n : ℕ) (v : State (Fin (2 ^ (n + 1))))
    (b : Bool) (x : Fin (2 ^ n)) :
    Matrix.mulVec (Source.onBinaryLabels (Source.leadingHadamard .empty n)
      OracleModel.emptyInterpretation).val v (qftPairEquiv n (finTwoEquiv.symm b, x)) =
    QuantumHadamard.hadamardOp (fun c => v (qftPairEquiv n (finTwoEquiv.symm c, x))) b := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [← (qftPairEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type, Source.qftSource_leading_binaryMatrix_pair,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← finTwoEquiv.symm.sum_comp]
  cases b <;>
    simp [Fintype.sum_bool, Gate.HOp, UnitaryOperator.ofMatrix, finTwoEquiv,
      QuantumHadamard.hadamardOp, QuantumHadamard.hscale, NormalizedVector.invSqrt2] <;> ring

private theorem tail_apply (n : ℕ)
    (body : UnitaryCircuit FourierGate.model .empty (QFTPrimitive.layout n))
    (v : State (Fin (2 ^ (n + 1)))) (b : Fin 2) (x : Fin (2 ^ n)) :
    Matrix.mulVec (Source.onBinaryLabels (Source.tailLayer .empty n body)
      OracleModel.emptyInterpretation).val v (qftPairEquiv n (b, x)) =
    Matrix.mulVec (Source.onBinaryLabels body OracleModel.emptyInterpretation).val
      (fun y => v (qftPairEquiv n (b, y))) x := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [← (qftPairEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type, Source.qftSource_tail_binaryMatrix_pair,
    ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private theorem sourceApply_succ (n : ℕ) (v : State (Fin (2 ^ (n + 1))))
    (b : Bool) (x : Fin (2 ^ n)) :
    sourceApply (n + 1) v (qftPairEquiv n (finTwoEquiv.symm b, x)) =
      QuantumHadamard.hadamardOp
        (fun c => sourceApply n (fun y => v (qftPairEquiv n (finTwoEquiv.symm c, y))) x) b := by
  simp only [sourceApply, source, Source.qftSource_binaryMatrix_seq]
  change Matrix.mulVec
    ((Source.onBinaryLabels (Source.leadingHadamard .empty n) OracleModel.emptyInterpretation).val *
      (Source.onBinaryLabels (Source.tailLayer .empty n (source n)) OracleModel.emptyInterpretation).val) v _ = _
  rw [← Matrix.mulVec_mulVec, leading_apply]
  exact congrArg (fun f : Bool → ℂ => QuantumHadamard.hadamardOp f b)
    (funext fun c => tail_apply n (source n) v (finTwoEquiv.symm c) x)

private theorem sourceApply_at (n : ℕ) (v : State (Fin (2 ^ n)))
    (x : QuantumHadamard.Register n) :
    sourceApply n v (QuantumHadamard.wireIndex n x) =
      QuantumHadamard.runCircuit (QuantumHadamard.circuit n)
        (fun y => v (QuantumHadamard.wireIndex n y)) x := by
  induction n with
  | zero =>
    simp only [sourceApply, source, Source.qftSource_binaryMatrix_identity]
    change Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℂ) v _ = _
    rw [Matrix.one_mulVec]
    rfl
  | succ n ih =>
    rcases x with ⟨b, x⟩
    rw [wireIndex_succ, sourceApply_succ]
    simp only [QuantumHadamard.circuit, QuantumHadamard.runCircuit,
      List.foldl_append, List.foldl_cons, List.foldl_nil, QuantumHadamard.liftLeft_apply,
      QuantumHadamard.hadamard, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change QuantumHadamard.hadamardOp _ b = QuantumHadamard.hadamardOp _ b
    congr 1
    funext c
    rw [ih]
    have ht := congrFun (QuantumHadamard.runCircuit_right (QuantumHadamard.circuit n)
      (fun y => v (QuantumHadamard.wireIndex (n + 1) y)) c) x
    exact (congrArg (fun f : State (QuantumHadamard.Register n) =>
      QuantumHadamard.runCircuit (QuantumHadamard.circuit n) f x)
      (funext fun y => congrArg v (wireIndex_succ n c y).symm)).trans ht.symm

/-- The actual native matrix agrees on every amplitude, not just the prepared
zero basis vector, with the uniform unitary used in the probability proof. -/
theorem executes (n : ℕ) (v : State (Fin (2 ^ n))) :
    NativePhaseGate.binaryApply (circuit n) v = QuantumHadamard.uniformUnitary n v := by
  have hm : NativePhaseGate.binaryMatrix (circuit n) =
      (Source.onBinaryLabels (source n) OracleModel.emptyInterpretation).val := by
    have hl := Lowering.lower_matrix .empty (source n) OracleModel.emptyInterpretation
    exact congrArg (fun U : UnitaryOperator (QFTPrimitive.layout n).register =>
      U.val.submatrix (QuantumSignature.qubitsIndexEquiv n).symm
        (QuantumSignature.qubitsIndexEquiv n).symm) hl
  funext y
  rw [NativePhaseGate.binaryApply, hm]
  change sourceApply n v y = _
  rw [show y = QuantumHadamard.wireIndex n ((QuantumHadamard.wireIndex n).symm y) by simp]
  rw [sourceApply_at]
  simp only [QuantumHadamard.uniformUnitary, QuantumHadamard.reindex_apply,
    Equiv.symm_apply_apply, QuantumHadamard.combined_executes]

private theorem source_eventCost (n : ℕ) :
    (source n).eventCost =
      ResourcePool.singleton (model := .quantum FourierGate.model .empty) (.gate .hadamard) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source, UnitaryCircuit.seq_eventCost, Source.tailLayer,
      UnitaryCircuit.placeAt_eventCost, ih]
    have hh : (Source.leadingHadamard .empty n).eventCost =
        ResourcePool.singleton (model := .quantum FourierGate.model .empty) (.gate .hadamard) := rfl
    rw [hh]
    let e : Resource.Event (.quantum FourierGate.model .empty) := .gate .hadamard
    change Multiset.replicate n e + {e} = e ::ₘ Multiset.replicate n e
    rw [← Multiset.singleton_add, add_comm]

/-- Exact event count of the actual compiled word: one native single-qubit H
per qubit, with no classical or coherent-query event. -/
theorem circuit_events (n : ℕ) : (circuit n).eventCost.card = n := by
  change (Lowering.lower .empty (source n)).eventCost.card = n
  rw [Lowering.lower_eventCost, source_eventCost,
    Lowering.expandedBudget_singleton_multiplicity]
  simp [Lowering.replacementEvents, ResourcePool.singleton]

/-- The same native word prepares the exact uniform state from all zeros. -/
theorem prepares_uniform (n : ℕ) :
    NativePhaseGate.binaryApply (circuit n) (QuantumPreparation.ket (0 : Fin (2 ^ n))) =
      fun _ => (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ := by
  rw [executes, QuantumHadamard.uniformUnitary_zero]

/-- Placement on the index register preserves arbitrary entanglement with a
finite spectator, since the actual native action is proved on every row. -/
noncomputable def withSpectator {J : Type*} (n : ℕ)
    (v : State (Fin (2 ^ n) × J)) : State (Fin (2 ^ n) × J) :=
  fun x => NativePhaseGate.binaryApply (circuit n) (fun y => v (y, x.2)) x.1

theorem withSpectator_correct {J : Type*} [Fintype J] (n : ℕ)
    (v : State (Fin (2 ^ n) × J)) :
    withSpectator n v = QuantumHadamard.liftLeft (QuantumHadamard.uniformUnitary n) v := by
  funext x
  exact congrFun (executes n (fun y => v (y, x.2))) x.1


private theorem lift_hadamard_involutive {X : Type*} [Fintype X]
    (v : State (Bool × X)) :
    QuantumHadamard.liftLeft QuantumHadamard.hadamard
      (QuantumHadamard.liftLeft QuantumHadamard.hadamard v) = v := by
  funext x
  change QuantumHadamard.hadamardOp
    (QuantumHadamard.hadamardOp (fun b => v (b, x.2))) x.1 = _
  exact congrFun (QuantumHadamard.hadamardOp_inverse (fun b => v (b, x.2))) x.1

private theorem lift_hadamard_commute {X : Type*} [Fintype X]
    (U : QuantumPreparation.Unitary X) (v : State (Bool × X)) :
    QuantumHadamard.liftRight U (QuantumHadamard.liftLeft QuantumHadamard.hadamard v) =
    QuantumHadamard.liftLeft QuantumHadamard.hadamard (QuantumHadamard.liftRight U v) := by
  funext x
  rcases x with ⟨b, x⟩
  cases b
  · change U.toLinearEquiv
      (QuantumHadamard.hscale • ((fun y => v (false, y)) + (fun y => v (true, y)))) x = _
    rw [U.toLinearEquiv.map_smul, U.toLinearEquiv.map_add]
    rfl
  · change U.toLinearEquiv
      (QuantumHadamard.hscale • ((fun y => v (false, y)) - (fun y => v (true, y)))) x = _
    rw [U.toLinearEquiv.map_smul]
    have hs : U.toLinearEquiv ((fun y => v (false, y)) - (fun y => v (true, y))) =
        U.toLinearEquiv (fun y => v (false, y)) - U.toLinearEquiv (fun y => v (true, y)) :=
      map_sub U.toLinearEquiv _ _
    exact congrArg (fun f : State X => (QuantumHadamard.hscale • f) x) hs

private theorem runCircuit_succ (n : ℕ) (v : State (QuantumHadamard.Register (n + 1))) :
    QuantumHadamard.runCircuit (QuantumHadamard.circuit (n + 1)) v =
      QuantumHadamard.liftLeft QuantumHadamard.hadamard
        (QuantumHadamard.liftRight (QuantumHadamard.combined (QuantumHadamard.circuit n)) v) := by
  funext x
  rcases x with ⟨b, x⟩
  simp only [QuantumHadamard.circuit, QuantumHadamard.runCircuit,
    List.foldl_append, List.foldl_cons, List.foldl_nil, QuantumHadamard.liftLeft_apply]
  apply congrArg (fun f : Bool → ℂ => QuantumHadamard.hadamard f b)
  funext c
  exact (congrFun (QuantumHadamard.runCircuit_right (QuantumHadamard.circuit n) v c) x).trans
    (congrFun (QuantumHadamard.combined_executes (QuantumHadamard.circuit n)
      (fun z => v (c, z))) x).symm

private theorem runCircuit_involutive (n : ℕ) (v : State (QuantumHadamard.Register n)) :
    QuantumHadamard.runCircuit (QuantumHadamard.circuit n)
      (QuantumHadamard.runCircuit (QuantumHadamard.circuit n) v) = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runCircuit_succ, runCircuit_succ, lift_hadamard_commute, lift_hadamard_involutive]
    funext x
    change QuantumHadamard.combined (QuantumHadamard.circuit n)
      (fun y => QuantumHadamard.combined (QuantumHadamard.circuit n)
        (fun z => v (x.1, z)) y) x.2 = _
    simp only [QuantumHadamard.combined_executes]
    exact congrFun (ih (fun z => v (x.1, z))) x.2

/-- The same literal Hadamard word is its own inverse. -/
theorem uniformUnitary_involutive (n : ℕ) (v : State (Fin (2 ^ n))) :
    QuantumHadamard.uniformUnitary n (QuantumHadamard.uniformUnitary n v) = v := by
  funext y
  have h := congrFun (runCircuit_involutive n
    (fun z => v (QuantumHadamard.wireIndex n z))) ((QuantumHadamard.wireIndex n).symm y)
  simpa only [QuantumHadamard.uniformUnitary, QuantumHadamard.reindex_apply,
    QuantumHadamard.combined_executes, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h

/-- The actual emitted native matrix implements the inverse used by the
amplification proof as well as the forward preparation. -/
theorem executes_inverse (n : ℕ) (v : State (Fin (2 ^ n))) :
    NativePhaseGate.binaryApply (circuit n) v = (QuantumHadamard.uniformUnitary n).inverse v := by
  rw [executes]
  have h := congrArg (QuantumHadamard.uniformUnitary n).inverse (uniformUnitary_involutive n v)
  simpa only [QuantumPreparation.Unitary.inverse_apply] using h

theorem withSpectator_inverse {J : Type*} [Fintype J] (n : ℕ)
    (v : State (Fin (2 ^ n) × J)) :
    withSpectator n v = (QuantumHadamard.liftLeft (QuantumHadamard.uniformUnitary n)).inverse v := by
  funext x
  exact congrFun (executes_inverse n (fun y => v (y, x.2))) x.1

end PESS.NativeHadamard
