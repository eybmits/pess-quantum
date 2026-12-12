import Analysis.FiniteAbelianCollisionControls
import Analysis.FiniteAbelianCollisionKick

/-! Compute the control word into a clean bit, apply the native Z
operation, and invert the word circuit. The rank and tag identify the
entire input basis, so the clean embedding is injective. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open SearchExecution SearchReindex QuantumAmplification FiniteAbelianRadixPrograms
open FiniteAbelianDigitProgram FiniteAbelianRadixNative
variable [∀ i, NeZero (d i)]
local notation "D₀" => Digits d
local notation "S₀" => SearchBasis (Digits d)
variable (target : Group q)
local notation "V₀" => value d a
local notation "n₀" => numbering d

open WordArithmeticQuantum CompactBoundaryWord NativePhaseGate
open WordArithmeticProgram

variable (ban : Option (Digits d))


def tap : Fin 1 → Fin 14 × Fin (w d) := fun _ => (guardResult (n:=3),0)

omit [∀ j, NeZero (q j)] in
theorem control_injective : Function.Injective (inputControls q d a target) := by
  intro x y H
  have fit : R d < 2 ^ w d := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w rangeBits; omega))
  have ra (z : S₀) : z.1.val < 2 ^ w d := (rankAddress d z.1).isLt.trans fit
  have ta (z : S₀) : z.2.val < 2 ^ w d := z.2.isLt.trans_le ((show 4 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by unfold w rangeBits; omega)))
  apply Prod.ext <;> apply Fin.ext
  · have F : BitVec.ofNat (w d) x.1.val = BitVec.ofNat (w d) y.1.val := congrFun H 0
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ra _)] using congrArg BitVec.toNat F
  · have F : BitVec.ofNat (w d) x.2.val = BitVec.ofNat (w d) y.2.val := congrFun H 1
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ta _)] using congrArg BitVec.toNat F

def phaseCircuit := kick (checkCode d ban) (tap d)

omit [∀ j, NeZero (q j)] in
theorem clean_phase (v : State S₀) :
    binaryApply (phaseCircuit d ban)
      (QuantumCleanCircuit.embedState (kickPort (checkCode d ban) (tap d) (inputControls q d a target)) v) =
    QuantumCleanCircuit.embedState (kickPort (checkCode d ban) (tap d) (inputControls q d a target))
      (phaseFlip (marker q d a target ban) v) := by
  apply clean_kick _ _ _ (control_injective q d a target)
  intro x
  exact congrFun (test_correct q d a target ban) x

private theorem port_injective {X : Type} {n m v : ℕ} [NeZero v]
    (p : WordArithmeticProgram.Program v n m) (out : Fin 1 → Fin m × Fin v)
    (port : X → Fin n → BitVec v) (inj : Function.Injective port) :
    Function.Injective (kickPort p out port) := by
  intro x y he
  have H : (port x,(0:QuantumAngleCircuit.Word 1),()) =
      (port y,(0:QuantumAngleCircuit.Word 1),()) :=
    embed_injective p out (Prod.ext he rfl)
  exact inj (congrArg Prod.fst H)

def physicalMark (v : State S₀) : State S₀ :=
  let port := kickPort (checkCode d ban) (tap d) (inputControls q d a target)
  binaryApply (phaseCircuit d ban) (QuantumCleanCircuit.embedState port v) ∘ port

omit [∀ j, NeZero (q j)] in
theorem physical_mark (v : State S₀) :
    physicalMark q d a target ban v = phaseFlip (marker q d a target ban) v := by
  unfold physicalMark
  dsimp only
  rw [clean_phase]
  funext z
  exact QuantumCleanCircuit.embedState_apply _
    (port_injective _ _ _ (control_injective q d a target)) _ z

/-- The measured search iterates the actual clean kickback circuit
between the initial Hadamards and the reflections. -/
def gateIterations : ℕ → State S₀
  | 0 => NativeSearchReflection.initial D₀
  | j+1 => NativeSearchReflection.reflection D₀ (physicalMark q d a target ban (gateIterations j))

omit [∀ j, NeZero (q j)] in
theorem gate_iterations (j : ℕ) :
    gateIterations q d a target ban j = run uniformSource (marker q d a target ban) j := by
  induction j with
  | zero => exact NativeSearchReflection.initial_correct _
  | succ j ih =>
    rw [gateIterations,NativeSearchReflection.reflection_correct,physical_mark,ih]
    rfl

end
end PESS.FiniteAbelianCollision
