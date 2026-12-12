import PESS.NativePhaseGate
import PESS.WordArithmeticQuantum

/-! A selected output bit of an arithmetic program gives a clean phase
on any injectively encoded domain. -/
namespace PESS.FiniteAbelianCollision
open QuantumAmplification QuantumCleanCircuit WordArithmeticQuantum WordArithmeticProgram NativePhaseGate
noncomputable section
set_option maxHeartbeats 550000

variable {X : Type} [Fintype X] {n m w : ℕ} [NeZero w] (p : Program w n m)
    (out : Fin 1 → Fin m × Fin w) (port : X → Fin n → BitVec w)

def kickPort (x : X) := (embed p out (port x,0,())).1

def kickBit := (AIGNative.refOutput (compiled p).aig (WordArithmeticNative.refs p out) 0).target

def kick := kickbackCircuit (code p out) (kickBit p out)

omit [Fintype X] in
theorem kick_output (x : X) : BooleanCompiler.read (kickBit p out)
    (BooleanCompiler.stepList (code p out) (kickPort p out port x)) =
    (p.eval (port x) (out 0).1).getLsbD (out 0).2.val := by
  let z := (port x,(0:QuantumAngleCircuit.Word 1),())
  unfold kickBit code kickPort
  rw [AIGNative.code_output _ _ _ _ (input_correct p out z)
    (CleanBitEmbedding.clean _ _ _) 0,WordArithmeticNative.output_denote]
  have zero := CleanBitEmbedding.read_output (3*(compiled p).aig.decls.size)
    (inputWord (port x)) (0:QuantumAngleCircuit.Word 1) 0
  exact congrArg (fun b => b ^^ (p.eval (port x) (out 0).1).getLsbD (out 0).2.val) zero |>.trans
    (Bool.false_xor _)

theorem clean_kick (inj : Function.Injective port) (mark : X → Bool)
    (agree : ∀ x, (p.eval (port x) (out 0).1).getLsbD (out 0).2.val = mark x) (v : State X) :
    binaryApply (kick p out) (embedState (kickPort p out port) v) =
      embedState (kickPort p out port) (phaseFlip mark v) := by
  apply kickback_refinement
  · intro x y he
    have H : (port x,(0:QuantumAngleCircuit.Word 1),()) =
        (port y,(0:QuantumAngleCircuit.Word 1),()) :=
      embed_injective p out (Prod.ext he rfl)
    exact inj (congrArg Prod.fst H)
  · intro x
    exact (kick_output p out port x).trans (agree x)

theorem kick_bound :
    let N := n*w+1+43*(w+1)^2*p.steps
    (kick p out).eventCost.card ≤ 2*(12*N+2)+1 ∧ physicalBits p 1 ≤ n*w+3*N+1 := by
  have H := (compiled_size p).trans (Nat.add_le_add_left p.cost_bound _)
  constructor
  · rw [kick,kickbackCircuit_events]
    have C := AIGNative.code_length (compiled p).aig (WordArithmeticNative.refs p out)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (C.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 12 H) _))) _
  · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ H) _) _

end
end PESS.FiniteAbelianCollision
