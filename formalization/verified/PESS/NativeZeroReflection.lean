module

public import PESS.NativePhaseGate
public import PESS.WordArithmeticQuantum

@[expose] public section

/-!
# Literal native source and flag reflections

Frequency and flag occupy one binary word. A three-instruction finite-word
program computes whether that word is nonzero. The actual compiled gate list,
one addressed Pauli-Z, and the reversed list implement the zero reflection.
All work and predicate bits are restored, on arbitrary superpositions.
-/

namespace PESS.NativeZeroReflection

open QuantumAlg QuantumAmplification QuantumPreparation QuantumCleanCircuit
open WordArithmeticProgram NativePhaseGate

set_option maxHeartbeats 1500000

abbrev Logical (r : ℕ) := Fin (2 ^ r) × Bool

/-- A literal packing: the flag is the most significant bit. -/
def label (r : ℕ) (x : Logical r) : BooleanCompiler.State (r + 1) :=
  ⟨x.1.val + (if x.2 then 2 ^ r else 0), by
    have hx := x.1.isLt
    rw [pow_succ]
    split <;> omega⟩

theorem label_injective (r : ℕ) : Function.Injective (label r) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;> simp only [label, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv
  all_goals try omega
  all_goals
    have hij : i = j := Fin.ext (by omega)
    exact Prod.ext hij rfl

@[simp] theorem label_zero (r : ℕ) : label r (0, false) = 0 := by
  apply Fin.ext
  rfl

def values (r : ℕ) (x : Logical r) : Fin 1 → BitVec (r + 1) :=
  fun _ => BitVec.ofFin (label r x)

theorem values_zero (r : ℕ) (x : Logical r) : values r x 0 = 0 ↔ x = (0, false) := by
  constructor
  · intro h
    apply label_injective r
    rw [label_zero]
    apply Fin.ext
    exact congrArg BitVec.toNat h
  · rintro rfl
    rfl

/-- Exactly three fixed-width instructions: zero, equality, and negation. -/
def program (r : ℕ) : Program (r + 1) 1 4 :=
  .step (.const 0) (.step (.equal 0 1) (.step (.bitnot 2) (.done 4)))

def outputs (r : ℕ) : Fin 1 → Fin 4 × Fin (r + 1) := fun _ => (3, 0)

theorem program_eval (r : ℕ) (v : Fin 1 → BitVec (r + 1)) :
    (program r).eval v 3 = ~~~(booleanWord (r + 1) (v 0 == 0)) := by
  simp [program, Program.eval, Op.eval, Fin.snoc]

theorem output_bit (r : ℕ) (x : Logical r) :
    (WordArithmeticQuantum.outputWord (program r) (outputs r) (values r x)).val.testBit 0 =
      decide (x ≠ (0, false)) := by
  have hb := fromBits_read 1
    (fun j => ((program r).eval (values r x) ((outputs r) j).1).getLsbD ((outputs r) j).2.val)
    (0 : Fin 1)
  change (WordArithmeticQuantum.outputWord (program r) (outputs r) (values r x)).val.testBit 0 = _ at hb
  rw [hb]
  have hbool (b : Bool) : (booleanWord (r + 1) b).getLsbD 0 = b := by
    cases b <;> simp [booleanWord]
  simp only [outputs, program_eval, Fin.val_zero, BitVec.getLsbD_not, Nat.zero_lt_succ, decide_true, Bool.true_and, hbool]
  by_cases h : x = (0, false)
  · have hv : values r x 0 = 0 := (values_zero r x).mpr h
    rw [hv]
    simp [h]
  · have hv : values r x 0 ≠ 0 := fun hz => h ((values_zero r x).mp hz)
    have hh : (values r x 0 == 0) = false := beq_eq_false_iff_ne.mpr hv
    simp only [hh, Bool.not_false, h, ne_eq, not_false_eq_true, decide_true]

abbrev physicalBits (r : ℕ) := WordArithmeticQuantum.physicalBits (program r) 1

/-- Input, graph work, and one predicate-output bit, in that order. -/
def embed (r : ℕ) (x : Logical r) : BooleanCompiler.State (physicalBits r) :=
  CleanBitEmbedding.encode (3 * (compiled (program r)).aig.decls.size)
    (WordArithmeticQuantum.inputWord (values r x)) (0 : QuantumAngleCircuit.Word 1)

theorem embed_injective (r : ℕ) : Function.Injective (embed r) := by
  intro x y h
  have hp : (WordArithmeticQuantum.inputWord (values r x), (0 : QuantumAngleCircuit.Word 1)) =
      (WordArithmeticQuantum.inputWord (values r y), (0 : QuantumAngleCircuit.Word 1)) :=
    CleanBitEmbedding.injective (1 * (r + 1)) (3 * (compiled (program r)).aig.decls.size) 1 h
  have hv := WordArithmeticQuantum.inputWord_injective (congrArg Prod.fst hp)
  have hl := congrArg BitVec.toFin (congrFun hv (0 : Fin 1))
  exact label_injective r hl

noncomputable def code (r : ℕ) : List (BooleanCompiler.Gate (physicalBits r)) :=
  WordArithmeticQuantum.code (program r) (outputs r)

def target (r : ℕ) : Fin (physicalBits r) :=
  ⟨1 * (r + 1) + 3 * (compiled (program r)).aig.decls.size, by unfold physicalBits WordArithmeticQuantum.physicalBits; omega⟩

/-- The actual emitted arithmetic computes precisely the required phase bit. -/
theorem predicate (r : ℕ) (x : Logical r) :
    BooleanCompiler.read (target r) (BooleanCompiler.stepList (code r) (embed r x)) =
      decide (x ≠ (0, false)) := by
  have hb := WordArithmeticQuantum.basis_action (J := Unit) (program r) (outputs r)
    (values r x, (0, ()))
  have hr := congrArg (fun z => BooleanCompiler.read (target r) z.1) hb
  change BooleanCompiler.read (target r) (BooleanCompiler.stepList (code r) (embed r x)) =
    BooleanCompiler.read (target r)
      (CleanBitEmbedding.encode (3 * (compiled (program r)).aig.decls.size)
        (WordArithmeticQuantum.inputWord (values r x))
        (QuantumAngleWorkspace.wordXor 0 (WordArithmeticQuantum.outputWord (program r) (outputs r) (values r x)))) at hr
  rw [QuantumAngleWorkspace.wordXor_zero_left] at hr
  have hout := CleanBitEmbedding.read_output (3 * (compiled (program r)).aig.decls.size)
    (WordArithmeticQuantum.inputWord (values r x))
    (WordArithmeticQuantum.outputWord (program r) (outputs r) (values r x)) (0 : Fin 1)
  change BooleanCompiler.read (target r) _ = _ at hout
  rw [hout] at hr
  exact hr.trans (output_bit r x)

/-- The actual native circuit has no unspecified predicate or phase oracle. -/
noncomputable def circuit (r : ℕ) : NativePhaseGate.Circuit (physicalBits r) :=
  kickbackCircuit (code r) (target r)

/-- Exact matrix action on the full clean subspace. Every ancillary bit is
restored to its initial value, with no data-dependent residual phase. -/
theorem executes (r : ℕ) (v : State (Logical r)) :
    binaryApply (circuit r) (embedState (embed r) v) =
      embedState (embed r) (zeroPhase (0, false) v) := by
  have h := kickback_refinement (code r) (target r) (embed r) (embed_injective r)
    (fun x => decide (x ≠ (0, false))) (predicate r) v
  have he : phaseFlip (fun x : Logical r => decide (x ≠ (0, false))) v = zeroPhase (0, false) v := by
    funext x
    simp only [phaseFlip, zeroPhase, decide_eq_true_eq]
    split_ifs <;> simp_all
  simpa only [circuit, he] using h

/-- Logical coordinates of the actual physical zero-reflection circuit. -/
noncomputable def run (r : ℕ) (v : State (Logical r)) : State (Logical r) :=
  fun x => binaryApply (circuit r) (embedState (embed r) v) (embed r x)

theorem run_correct (r : ℕ) (v : State (Logical r)) : run r v = zeroPhase (0, false) v := by
  funext x
  rw [run, executes]
  exact embedState_apply _ (embed_injective r) _ x

theorem program_cost (r : ℕ) : (program r).cost = 4 * (r + 1) := by
  simp [program, Program.cost, Op.cost]

theorem graph_size_bound (r : ℕ) : (compiled (program r)).aig.decls.size ≤ 5 * (r + 1) + 1 := by
  have h := compiled_size (program r)
  rw [program_cost] at h
  omega

theorem code_length_bound (r : ℕ) : (code r).length ≤ 60 * (r + 1) + 14 := by
  have h := AIGNative.code_length (compiled (program r)).aig (WordArithmeticNative.refs (program r) (outputs r))
  have hg := graph_size_bound r
  change (code r).length ≤ _ at h
  omega

theorem circuit_event_bound (r : ℕ) : (circuit r).eventCost.card ≤ 120 * (r + 1) + 29 := by
  rw [circuit, kickbackCircuit_events]
  have h := code_length_bound r
  omega

theorem physicalBits_bound (r : ℕ) : physicalBits r ≤ 16 * (r + 1) + 4 := by
  have h := graph_size_bound r
  unfold physicalBits WordArithmeticQuantum.physicalBits
  omega

/-- The original flag is the top bit of its literal packed register. -/
theorem label_flag (r : ℕ) (x : Logical r) :
    BooleanCompiler.read ⟨r, by omega⟩ (label r x) = x.2 := by
  rcases x with ⟨j, b⟩
  have hj := j.isLt
  have hp : 0 < 2 ^ r := by positivity
  rw [BooleanCompiler.read, Nat.testBit_eq_decide_div_mod_eq]
  cases b
  · simp [label, Nat.div_eq_of_lt hj]
  · have hd : (j.val + 2 ^ r) / 2 ^ r = 1 := by rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hj]
    simp [label, hd]

/-- A flag phase is literally one addressed single-qubit Z gate. -/
noncomputable def flagCircuit (r : ℕ) : NativePhaseGate.Circuit (r + 1) :=
  zCircuit ⟨r, by omega⟩

noncomputable def flagRun (r : ℕ) (v : State (Logical r)) : State (Logical r) :=
  fun x => binaryApply (flagCircuit r) (embedState (label r) v) (label r x)

theorem flagRun_correct (r : ℕ) (v : State (Logical r)) :
    flagRun r v = phaseFlip (fun x => x.2) v := by
  funext x
  simp only [flagRun, flagCircuit, zCircuit_apply, zState, label_flag,
    embedState_apply _ (label_injective r), phaseFlip]

theorem flagCircuit_events (r : ℕ) : (flagCircuit r).eventCost.card = 1 :=
  zCircuit_events _

end PESS.NativeZeroReflection
