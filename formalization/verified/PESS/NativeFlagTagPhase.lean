module

public import PESS.NativePhaseGate
public import PESS.WordArithmeticQuantum

@[expose] public section

/-!
# A literal native phase on one flag and the zero search tag

The dense predicate computes only the witness flag. This fixed three-bit
native wrapper also checks the two-bit tag, as required by padded search.
Its two-instruction equality program and one Pauli-Z gate have no table or
predicate oracle. Every temporary bit is restored on arbitrary amplitudes.
-/

namespace PESS.NativeFlagTagPhase

open QuantumAmplification QuantumCleanCircuit QuantumAngleCircuit
open WordArithmeticProgram NativePhaseGate

set_option maxHeartbeats 1500000

abbrev Logical := Word 1 × Fin 4

def label (x : Logical) : BooleanCompiler.State 3 :=
  ⟨x.1.val + 2 * x.2.val, by have := x.1.isLt; have := x.2.isLt; norm_num at *; omega⟩

theorem label_injective : Function.Injective label := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hv := congrArg Fin.val h
  have ha := a.isLt
  have hc := c.isLt
  change a.val + 2 * b.val = c.val + 2 * d.val at hv
  norm_num at ha hc
  have hac : a = c := Fin.ext (by omega)
  have hbd : b = d := Fin.ext (by omega)
  exact Prod.ext hac hbd

def mark (x : Logical) : Bool := x.1.val.testBit 0 && decide (x.2 = 0)

def values (x : Logical) : Fin 1 → BitVec 3 := fun _ => BitVec.ofFin (label x)

def program : Program 3 1 3 :=
  .step (.const 1) (.step (.equal 0 1) (.done 3))

def outputs : Fin 1 → Fin 3 × Fin 3 := fun _ => (2, 0)

theorem program_eval (v : Fin 1 → BitVec 3) :
    program.eval v 2 = booleanWord 3 (v 0 == 1) := by
  simp [program, Program.eval, Op.eval, Fin.snoc]

theorem output_bit (x : Logical) :
    (WordArithmeticQuantum.outputWord program outputs (values x)).val.testBit 0 = mark x := by
  have hb := fromBits_read 1
    (fun j => (program.eval (values x) (outputs j).1).getLsbD (outputs j).2.val) (0 : Fin 1)
  change (WordArithmeticQuantum.outputWord program outputs (values x)).val.testBit 0 = _ at hb
  rw [hb]
  simp only [outputs, program_eval, Fin.val_zero]
  rcases x with ⟨b, tag⟩
  fin_cases b <;> fin_cases tag <;> decide

abbrev physicalBits := WordArithmeticQuantum.physicalBits program 1

def embed (x : Logical) : BooleanCompiler.State physicalBits :=
  CleanBitEmbedding.encode (3 * (compiled program).aig.decls.size)
    (WordArithmeticQuantum.inputWord (values x)) (0 : Word 1)

theorem embed_injective : Function.Injective embed := by
  intro x y h
  have hp : (WordArithmeticQuantum.inputWord (values x), (0 : Word 1)) =
      (WordArithmeticQuantum.inputWord (values y), (0 : Word 1)) :=
    CleanBitEmbedding.injective 3 (3 * (compiled program).aig.decls.size) 1 h
  have hv := WordArithmeticQuantum.inputWord_injective (congrArg Prod.fst hp)
  exact label_injective (congrArg BitVec.toFin (congrFun hv (0 : Fin 1)))

noncomputable def code : List (BooleanCompiler.Gate physicalBits) :=
  WordArithmeticQuantum.code program outputs

def target : Fin physicalBits :=
  ⟨3 + 3 * (compiled program).aig.decls.size, by unfold physicalBits WordArithmeticQuantum.physicalBits; omega⟩

theorem predicate (x : Logical) :
    BooleanCompiler.read target (BooleanCompiler.stepList code (embed x)) = mark x := by
  have hb := WordArithmeticQuantum.basis_action (J := Unit) program outputs (values x, (0, ()))
  have hr := congrArg (fun z => BooleanCompiler.read target z.1) hb
  change BooleanCompiler.read target (BooleanCompiler.stepList code (embed x)) =
    BooleanCompiler.read target (CleanBitEmbedding.encode (3 * (compiled program).aig.decls.size)
      (WordArithmeticQuantum.inputWord (values x))
      (QuantumAngleWorkspace.wordXor 0 (WordArithmeticQuantum.outputWord program outputs (values x)))) at hr
  rw [QuantumAngleWorkspace.wordXor_zero_left] at hr
  have hout := CleanBitEmbedding.read_output (3 * (compiled program).aig.decls.size)
    (WordArithmeticQuantum.inputWord (values x))
    (WordArithmeticQuantum.outputWord program outputs (values x)) (0 : Fin 1)
  change BooleanCompiler.read target _ = _ at hout
  rw [hout] at hr
  exact hr.trans (output_bit x)

noncomputable def circuit : NativePhaseGate.Circuit physicalBits :=
  kickbackCircuit code target

theorem executes (v : State Logical) :
    binaryApply circuit (embedState embed v) = embedState embed (phaseFlip mark v) :=
  kickback_refinement code target embed embed_injective mark predicate v

noncomputable def run (v : State Logical) : State Logical :=
  fun x => binaryApply circuit (embedState embed v) (embed x)

theorem run_correct (v : State Logical) : run v = phaseFlip mark v := by
  funext x
  rw [run, executes]
  exact embedState_apply _ embed_injective _ x

theorem program_cost : program.cost = 12 := by
  simp [program, Program.cost, Op.cost]

theorem graph_size_bound : (compiled program).aig.decls.size ≤ 16 := by
  have h := compiled_size program
  rw [program_cost] at h
  omega

theorem code_length_bound : code.length ≤ 194 := by
  have h := AIGNative.code_length (compiled program).aig (WordArithmeticNative.refs program outputs)
  have hg := graph_size_bound
  change code.length ≤ _ at h
  omega

theorem circuit_event_bound : circuit.eventCost.card ≤ 389 := by
  rw [circuit, kickbackCircuit_events]
  have h := code_length_bound
  omega

theorem physicalBits_bound : physicalBits ≤ 52 := by
  have h := graph_size_bound
  unfold physicalBits WordArithmeticQuantum.physicalBits
  omega

end PESS.NativeFlagTagPhase
