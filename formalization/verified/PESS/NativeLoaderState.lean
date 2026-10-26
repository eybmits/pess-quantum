module

public import PESS.NativeLoaderExecution
public import PESS.CleanBitEmbedding
public import PESS.WordArithmeticQuantum

@[expose] public section

/-!
# The emitted arithmetic circuits on arbitrary quantum superpositions

The logical frequency and angle registers are injected into the actual
input/output wires of the compiled AIG, with all work wires zero.  A spectator
flag may be entangled with both registers.  Execution is the permutation
induced by the literal native gate list, extended linearly to amplitudes.
The resulting clean-subspace identity instantiates the compute/uncompute
interface of `QuantumAngleWorkspace`.
-/

open scoped BigOperators

namespace PESS.NativeLoaderState

set_option maxHeartbeats 1200000

open NativeLoaderExecution RawLoaderSafeTrace QuantumAngleEncoding
open QuantumAngleWorkspace QuantumCleanCircuit QuantumAmplification
open WordArithmeticProgram AIGNative

variable {m q R : ℕ}

theorem frequency_fits (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : j.val < 2 ^ (1 * loaderWidth p B R d a) := by
  have hw : R.log2 + 1 ≤ 1 * loaderWidth p B R d a := by
    unfold loaderWidth CoefficientProgramSafe.paddedWidth CoefficientProgramSafe.insideWidth
    omega
  exact j.isLt.trans ((Nat.lt_log2_self : R < 2 ^ (R.log2 + 1)).trans_le
    (Nat.pow_le_pow_right (by omega) hw))

def inputWord (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    BooleanCompiler.State (1 * loaderWidth p B R d a) :=
  ⟨j.val, frequency_fits p B R d a j⟩

def embed (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (x : Fin R × (QuantumAngleCircuit.Word (width p) × Bool)) :
    BooleanCompiler.State (physicalBits p B R beta d a) × Bool :=
  (CleanBitEmbedding.encode (3 * (graph p B R beta d a).aig.decls.size)
    (inputWord p B R d a x.1) x.2.1, x.2.2)

theorem embed_injective (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    Function.Injective (embed (R := R) p B beta d a) := by
  intro x y h
  have hbits := congrArg Prod.fst h
  have hp : (inputWord p B R d a x.1, x.2.1) = (inputWord p B R d a y.1, y.2.1) :=
    CleanBitEmbedding.injective (1 * loaderWidth p B R d a)
    (3 * (graph p B R beta d a).aig.decls.size) (width p) hbits
  have hi : x.1 = y.1 := Fin.ext (congrArg (fun z => z.1.val) hp)
  have ho : x.2.1 = y.2.1 := congrArg Prod.snd hp
  have hf : x.2.2 = y.2.2 := by simpa only [embed] using congrArg Prod.snd h
  exact Prod.ext hi (Prod.ext ho hf)

noncomputable def code (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    List (BooleanCompiler.Gate (physicalBits p B R beta d a)) :=
  AIGNative.code (graph p B R beta d a).aig
    (WordArithmeticNative.refs (lowered p B R beta d a).code
      (RawWordNative.outputBits (builder p B beta d a).code (outputs p B R beta d a)))

theorem input_correct (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (x : Fin R × (QuantumAngleCircuit.Word (width p) × Bool))
    (i : Fin (1 * loaderWidth p B R d a)) :
    BooleanCompiler.read (inputWire (by unfold physicalBits; omega) i)
      (embed p B beta d a x).1 =
      assignment (fun r => SignedWord.encode (loaderWidth p B R d a)
        (RawLoaderProgram.initial x.1 r)) i := by
  have hi : i.val < loaderWidth p B R d a := by simpa only [Nat.one_mul] using i.isLt
  change BooleanCompiler.read ⟨i.val, _⟩
    (CleanBitEmbedding.encode _ (inputWord p B R d a x.1) x.2.1) = _
  rw [CleanBitEmbedding.read_input]
  simp only [BooleanCompiler.read, inputWord, assignment, RawLoaderProgram.initial,
    SignedWord.encode, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt hi,
    decide_eq_true hi, Bool.true_and]

theorem output_denote [NeZero q] (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) (k : Fin (width p)) :
    Std.Sat.AIG.denote
      (assignment (fun r => SignedWord.encode (loaderWidth p B R d a)
        (RawLoaderProgram.initial j r)))
      ⟨(graph p B R beta d a).aig,
        WordArithmeticNative.refs (lowered p B R beta d a).code
          (RawWordNative.outputBits (builder p B beta d a).code (outputs p B R beta d a)) k⟩ =
      (word p B beta d a j).val.testBit k.val := by
  rw [WordArithmeticNative.output_denote]
  simp only [RawWordNative.outputBits, outputs, Fin.val_castLE]
  rw [compiled_value p B hB beta d a j]
  have hk : k.val < loaderWidth p B R d a := by
    have := k.isLt
    unfold loaderWidth
    omega
  simp only [SignedWord.encode, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat,
    decide_eq_true hk, Bool.true_and]

/-- Bitwise correctness of every emitted gate, including every work wire. -/
theorem basis_action [NeZero q] (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (x : Fin R × (QuantumAngleCircuit.Word (width p) × Bool)) :
    ((classicalEquiv (code p B R beta d a)).prodCongr (Equiv.refl Bool))
        (embed p B beta d a x) =
      embed p B beta d a (computeBasis (word p B beta d a) x) := by
  apply Prod.ext
  · change BooleanCompiler.stepList (code p B R beta d a) (embed p B beta d a x).1 = _
    apply BooleanCompiler.state_ext
    intro i
    by_cases hi : i.val < 1 * loaderWidth p B R d a +
        3 * (graph p B R beta d a).aig.decls.size
    · rw [code, AIGNative.code_restores _ _ _ i hi]
      exact CleanBitEmbedding.read_before _ _ _ _ i hi
    · let k : Fin (width p) := ⟨i.val - (1 * loaderWidth p B R d a +
          3 * (graph p B R beta d a).aig.decls.size), by
        have := i.isLt
        change i.val < 1 * loaderWidth p B R d a +
          3 * (graph p B R beta d a).aig.decls.size + width p at this
        omega⟩
      have he : i = (refOutput (graph p B R beta d a).aig
          (WordArithmeticNative.refs (lowered p B R beta d a).code
            (RawWordNative.outputBits (builder p B beta d a).code (outputs p B R beta d a))) k).target := by
        apply Fin.ext
        simp only [refOutput, k]
        omega
      rw [he, code, AIGNative.code_output _ _ _ _ (input_correct p B beta d a x)
        (CleanBitEmbedding.clean _ _ _) k, output_denote p B hB beta d a x.1 k]
      change (BooleanCompiler.read ⟨_, _⟩ (CleanBitEmbedding.encode _ _ x.2.1) ^^
          (word p B beta d a x.1).val.testBit k.val) =
        BooleanCompiler.read ⟨_, _⟩ (CleanBitEmbedding.encode _ _
          (wordXor x.2.1 (word p B beta d a x.1)))
      rw [CleanBitEmbedding.read_output, CleanBitEmbedding.read_output]
      simp only [BooleanCompiler.read, wordXor, Nat.testBit_xor]
  · rfl

noncomputable def nativeWithFlag (p B : ℕ) (beta : Bool) (d : Fin m → ℕ)
    (a : Fin m → ZMod q)
    (v : State (BooleanCompiler.State (physicalBits p B R beta d a) × Bool)) :=
  WordArithmeticQuantum.NativeMatrix.withSpectator (code p B R beta d a) v

/-- Exact equality on arbitrary amplitudes, including an entangled spectator.
There is no phase qualification and no residual work-register garbage. -/
theorem executes [NeZero q] (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :
    nativeWithFlag p B beta d a (embedState (embed p B beta d a) v) =
      embedState (embed p B beta d a) (computeState (word p B beta d a) v) := by
  rw [nativeWithFlag, WordArithmeticQuantum.NativeMatrix.withSpectator_eq]
  exact refinement _ (computeEquiv (word p B beta d a)) (embed p B beta d a)
    (basis_action p B hB beta d a) v

/-- Logical coordinates of the actual physical circuit, on its proved clean
input subspace.  The restriction is a change of representation, not a gate. -/
noncomputable def logicalAction (p B : ℕ) (beta : Bool) (d : Fin m → ℕ)
    (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :
    State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool)) :=
  fun x => nativeWithFlag p B beta d a (embedState (embed p B beta d a) v)
    (embed p B beta d a x)

theorem logicalAction_correct [NeZero q] (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :
    logicalAction p B beta d a v = computeState (word p B beta d a) v := by
  funext x
  unfold logicalAction
  rw [executes p B hB beta d a]
  exact embedState_apply _ (embed_injective p B beta d a) _ x

noncomputable def runAngle (p B : ℕ) (axis beta : Bool) (d : Fin m → ℕ)
    (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :=
  logicalAction p B beta d a
    (executeWithIndex (QuantumAngleEncoding.angleCode p axis) (logicalAction p B beta d a v))

theorem runAngle_correct [NeZero q] (p B : ℕ) (hB : 0 < B) (axis beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :
    runAngle p B axis beta d a v =
      QuantumAngleWorkspace.runAngle p axis (word p B beta d a) v := by
  simp only [runAngle, logicalAction_correct p B hB, QuantumAngleWorkspace.runAngle]

noncomputable def runLoader (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :=
  runAngle p B false false d a (runAngle p B true true d a (runAngle p B false false d a v))

/-- The numeric unitary used by the success proof is realized by three actual
native compute/rotate/uncompute blocks, each with restored scratch. -/
theorem runLoader_zero [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (v : State (Fin R × Bool)) :
    runLoader p B d a (zeroAngle v) =
      zeroAngle (QuantumNumericLoader.unitary p (NumericClipping.padded p B d a) v) := by
  simp only [runLoader, runAngle_correct p B hB]
  exact QuantumAngleWorkspace.runLoader_zero p (NumericClipping.padded p B d a)
    (RawLoaderProgram.padded_rational_bound p B d a) v

end PESS.NativeLoaderState
