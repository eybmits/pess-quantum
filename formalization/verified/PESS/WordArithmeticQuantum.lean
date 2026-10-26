module

public import PESS.WordArithmeticNative
public import PESS.CleanBitEmbedding
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.Gate.Unitary
import all QuantumAlg.Core.Base.State.Normalized

@[expose] public section

/-!
# Complete finite-word arithmetic on clean quantum superpositions

Any compiled straight-line word program may select an arbitrary packed
output bit list. Its literal X/CNOT/Toffoli word XORs those evaluated bits
into a target word and restores every input and scratch bit. The theorem
holds on arbitrary amplitudes and with an arbitrary finite spectator
register, including entangled inputs. No integer-range hypothesis is needed:
the independent specification is the program's exact finite-word semantics.
-/

namespace PESS.WordArithmeticQuantum

open WordArithmeticProgram WordArithmeticNative AIGNative
open QuantumCleanCircuit QuantumAngleWorkspace QuantumAmplification

set_option maxHeartbeats 1500000

noncomputable instance bitVecFintype (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w))
    { toFun := BitVec.ofFin
      invFun := BitVec.toFin
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {w n m r : ℕ} [NeZero w]

/-- Read back the actual word-major input-bit representation. -/
theorem assignment_source (values : Fin n → BitVec w) (reg : Fin n) (bit : Fin w) :
    assignment values (sourceWire w reg bit) = (values reg).getLsbD bit.val := by
  have hdiv : (reg.val * w + bit.val) / w = reg.val := by
    simp [Nat.add_div, Nat.mul_div_left _ (NeZero.pos w), Nat.div_eq_of_lt bit.isLt,
      Nat.mod_eq_of_lt bit.isLt, show ¬w ≤ bit.val by omega, NeZero.pos w]
  have hmod : (reg.val * w + bit.val) % w = bit.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt bit.isLt]
  simp only [assignment, sourceWire, hdiv, hmod]

/-- All initial finite words, with exactly their actual bit ordering. -/
def inputWord (values : Fin n → BitVec w) : BooleanCompiler.State (n * w) :=
  fromBits (n * w) (assignment values)

theorem inputWord_injective : Function.Injective (inputWord (w := w) (n := n)) := by
  intro values other h
  have hb := fromBits_injective (n * w) h
  funext reg
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simpa only [assignment_source] using congrFun hb (sourceWire w reg ⟨bit, hbit⟩)

/-- Selected result bits evaluated by the independent word interpreter. -/
def outputWord (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (values : Fin n → BitVec w) : QuantumAngleCircuit.Word r :=
  fromBits r fun j => (p.eval values (outputs j).1).getLsbD (outputs j).2.val

abbrev physicalBits (p : Program w n m) (r : ℕ) : ℕ :=
  n * w + 3 * (compiled p).aig.decls.size + r

variable {J : Type*}

/-- The spectator is a separate register, with no restriction on its value. -/
def embed (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (x : (Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) :
    BooleanCompiler.State (physicalBits p r) × J :=
  (CleanBitEmbedding.encode (3 * (compiled p).aig.decls.size) (inputWord x.1) x.2.1, x.2.2)

theorem embed_injective (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    Function.Injective (embed (J := J) p outputs) := by
  intro x y h
  have hp : (inputWord x.1, x.2.1) = (inputWord y.1, y.2.1) :=
    CleanBitEmbedding.injective (n * w) (3 * (compiled p).aig.decls.size) r (congrArg Prod.fst h)
  have hi : x.1 = y.1 := inputWord_injective (congrArg Prod.fst hp)
  have ho : x.2.1 = y.2.1 := congrArg Prod.snd hp
  have hj : x.2.2 = y.2.2 := by simpa only [embed] using congrArg Prod.snd h
  exact Prod.ext hi (Prod.ext ho hj)

/-- The actual emitted native reversible word, including cleanup. -/
noncomputable def code (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    List (BooleanCompiler.Gate (physicalBits p r)) :=
  AIGNative.code (compiled p).aig (refs p outputs)

/-- Logical compute by XOR, preserving all original inputs and spectators. -/
def basis (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (x : (Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) :
    (Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J) :=
  (x.1, wordXor x.2.1 (outputWord p outputs x.1), x.2.2)

theorem basis_involutive (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    Function.Involutive (basis (J := J) p outputs) := by
  rintro ⟨values, out, tag⟩
  simp only [basis, wordXor_cancel]

def logicalEquiv (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) ≃
      ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) where
  toFun := basis p outputs
  invFun := basis p outputs
  left_inv := basis_involutive p outputs
  right_inv := basis_involutive p outputs

theorem input_correct (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (x : (Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) (i : Fin (n * w)) :
    BooleanCompiler.read (inputWire (by unfold physicalBits; omega) i) (embed p outputs x).1 =
      assignment x.1 i := by
  change BooleanCompiler.read ⟨i.val, _⟩
    (CleanBitEmbedding.encode _ (inputWord x.1) x.2.1) = _
  rw [CleanBitEmbedding.read_input, inputWord, fromBits_read]

theorem output_denote (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (values : Fin n → BitVec w) (j : Fin r) :
    Std.Sat.AIG.denote (assignment values) ⟨(compiled p).aig, refs p outputs j⟩ =
      (outputWord p outputs values).val.testBit j.val := by
  rw [WordArithmeticNative.output_denote]
  exact (fromBits_read r (fun j => (p.eval values (outputs j).1).getLsbD (outputs j).2.val) j).symm

/-- Exact basis action of the emitted native word, including all work bits. -/
theorem basis_action (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (x : (Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) :
    ((classicalEquiv (code p outputs)).prodCongr (Equiv.refl J)) (embed p outputs x) =
      embed p outputs (basis p outputs x) := by
  apply Prod.ext
  · change BooleanCompiler.stepList (code p outputs) (embed p outputs x).1 = _
    apply BooleanCompiler.state_ext
    intro i
    by_cases hi : i.val < n * w + 3 * (compiled p).aig.decls.size
    · rw [code, AIGNative.code_restores _ _ _ i hi]
      exact CleanBitEmbedding.read_before _ _ _ _ i hi
    · let k : Fin r := ⟨i.val - (n * w + 3 * (compiled p).aig.decls.size), by
        have := i.isLt
        change i.val < n * w + 3 * (compiled p).aig.decls.size + r at this
        omega⟩
      have he : i = (refOutput (compiled p).aig (refs p outputs) k).target := by
        apply Fin.ext
        simp only [refOutput, k]
        omega
      rw [he, code, AIGNative.code_output _ _ _ _ (input_correct p outputs x)
        (CleanBitEmbedding.clean _ _ _) k, output_denote p outputs x.1 k]
      change (BooleanCompiler.read ⟨_, _⟩ (CleanBitEmbedding.encode _ _ x.2.1) ^^
          (outputWord p outputs x.1).val.testBit k.val) =
        BooleanCompiler.read ⟨_, _⟩ (CleanBitEmbedding.encode _ _
          (wordXor x.2.1 (outputWord p outputs x.1)))
      rw [CleanBitEmbedding.read_output, CleanBitEmbedding.read_output]
      simp only [BooleanCompiler.read, wordXor, Nat.testBit_xor]
  · rfl

noncomputable def nativeWithSpectator (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State (BooleanCompiler.State (physicalBits p r) × J)) :=
  permutationState ((classicalEquiv (code p outputs)).prodCongr (Equiv.refl J)) v

def logicalState (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J))) :=
  permutationState (logicalEquiv p outputs) v

variable [Fintype J]

/-- Exact clean-subspace execution on arbitrary amplitudes, with no phase
qualification and no restriction on entanglement with the spectator. -/
theorem executes (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J))) :
    nativeWithSpectator p outputs (embedState (embed p outputs) v) =
      embedState (embed p outputs) (logicalState p outputs v) :=
  refinement _ (logicalEquiv p outputs) (embed p outputs) (basis_action p outputs) v

/-- Restrict the real clean-subspace action to its logical coordinates. -/
noncomputable def logicalAction (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J))) :
    State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J)) :=
  fun x => nativeWithSpectator p outputs (embedState (embed p outputs) v) (embed p outputs x)

theorem logicalAction_correct (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J))) :
    logicalAction p outputs v = logicalState p outputs v := by
  funext x
  unfold logicalAction
  rw [executes]
  exact embedState_apply _ (embed_injective p outputs) _ x


namespace NativeMatrix

open QuantumAlg

/-- An entry of the matrix of the literal native gate sequence, in the
same little-endian labels used by the clean embedding. -/
noncomputable def matrix {width : ℕ} (gates : List (BooleanCompiler.Gate width))
    (row col : BooleanCompiler.State width) : ℂ :=
  ((BooleanCompiler.nativeProgram gates).matrix OracleModel.emptyInterpretation)
    ((QubitLayout.canonical width).basisEquiv.symm row)
    ((QubitLayout.canonical width).basisEquiv.symm col)

theorem matrix_entry {width : ℕ} (gates : List (BooleanCompiler.Gate width))
    (row col : BooleanCompiler.State width) :
    matrix gates row col = if row = BooleanCompiler.stepList gates col then 1 else 0 := by
  have hk := congrArg
    (fun v : NormalizedVector (QubitLayout.canonical width).toQuantum.register =>
      v.vec ((QubitLayout.canonical width).basisEquiv.symm row))
    (BooleanCompiler.nativeProgram_action gates col)
  change ((BooleanCompiler.nativeProgram gates).matrix OracleModel.emptyInterpretation).applyVec
    (NormalizedVector.ket ((QubitLayout.canonical width).basisEquiv.symm col)).vec
    ((QubitLayout.canonical width).basisEquiv.symm row) = _ at hk
  simp only [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket, NormalizedVector.ket_apply] at hk
  simpa only [matrix, Equiv.apply_eq_iff_eq] using hk

/-- Actual matrix-vector multiplication, for arbitrary amplitudes. -/
noncomputable def apply {width : ℕ} (gates : List (BooleanCompiler.Gate width))
    (v : State (BooleanCompiler.State width)) : State (BooleanCompiler.State width) :=
  fun row => ∑ col, matrix gates row col * v col

theorem apply_eq_nativeState {width : ℕ} (gates : List (BooleanCompiler.Gate width))
    (v : State (BooleanCompiler.State width)) : apply gates v = nativeState gates v := by
  funext row
  have hp (col : BooleanCompiler.State width) :
      row = BooleanCompiler.stepList gates col ↔ col = (classicalEquiv gates).symm row := by
    constructor
    · intro h
      apply (classicalEquiv gates).injective
      rw [Equiv.apply_symm_apply]
      exact h.symm
    · intro h
      rw [h]
      exact (Equiv.apply_symm_apply (classicalEquiv gates) row).symm
  simp only [apply, matrix_entry]
  simp_rw [hp]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- The emitted matrix acts as identity on every spectator coordinate. -/
noncomputable def withSpectator {width : ℕ} {K : Type*}
    (gates : List (BooleanCompiler.Gate width))
    (v : State (BooleanCompiler.State width × K)) : State (BooleanCompiler.State width × K) :=
  fun x => apply gates (fun y => v (y, x.2)) x.1

theorem withSpectator_eq {width : ℕ} {K : Type*}
    (gates : List (BooleanCompiler.Gate width))
    (v : State (BooleanCompiler.State width × K)) :
    withSpectator gates v =
      permutationState ((classicalEquiv gates).prodCongr (Equiv.refl K)) v := by
  funext x
  unfold withSpectator
  rw [apply_eq_nativeState]
  rfl

end NativeMatrix

/-- Directly stated for the actual emitted QuantumAlg matrix, with the
spectator tensored by identity. This closes the basis-to-quantum connection
without postulating a separate permutation oracle. -/
theorem matrix_executes (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (v : State ((Fin n → BitVec w) × (QuantumAngleCircuit.Word r × J))) :
    NativeMatrix.withSpectator (code p outputs) (embedState (embed p outputs) v) =
      embedState (embed p outputs) (logicalState p outputs v) := by
  rw [NativeMatrix.withSpectator_eq]
  exact executes p outputs v

end PESS.WordArithmeticQuantum
