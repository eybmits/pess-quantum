import Analysis.QRACMPreparedTrialWord

/-! Native readback into the original label, including an arbitrary initial
mask word and entanglement with every trial. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumCleanCircuit QuantumAngleCircuit QuantumAngleWorkspace
open PaperWindowTickets WordArithmeticProgram

noncomputable section

set_option maxHeartbeats 1500000

private theorem trialWordOutput {b c : ℕ} [NeZero b] (options : Fin c → Option (BitVec b)) :
    let C := firstTrialWord (w:=b) (trialRefs c)
    WordArithmeticQuantum.outputWord C.code (firstTrialWordBits (trialRefs c)) (trialNames options) =
      (firstWord (List.ofFn options)).toFin := by
  dsimp only [WordArithmeticQuantum.outputWord,firstTrialWordBits]
  rw [firstTrialWord_names]
  exact TableWordQuantum.fromBits_word _

variable {X : Type} [Fintype X] {b c : ℕ} [NeZero b]

private def trialXorFrame (options : X → Fin c → Option (BitVec b)) (x : X × Word b) :
    (Fin (c+c) → BitVec b) × (Word b × X) := (trialNames (options x.1),(x.2,x.1))

omit [Fintype X] [NeZero b] in
private theorem trialXorFrame_injective (options : X → Fin c → Option (BitVec b)) :
    Function.Injective (trialXorFrame options) := by
  intro x y he
  exact Prod.ext (congrArg (fun z => z.2.2) he) (congrArg (fun z => z.2.1) he)

/-- The selected word XOR is the literal native multiplexer acting on the
supplied clean candidate words and arbitrary original label. -/
def nativeTrialXor (options : X → Fin c → Option (BitVec b)) (v : State (X × Word b)) :
    State (X × Word b) :=
  let C := firstTrialWord (w:=b) (trialRefs c)
  fun x => WordArithmeticQuantum.logicalAction C.code (firstTrialWordBits (trialRefs c))
    (embedState (trialXorFrame options) v) (trialXorFrame options x)

theorem nativeTrialXor_correct (options : X → Fin c → Option (BitVec b)) (v : State (X × Word b)) :
    nativeTrialXor options v = fun x =>
      v (x.1,wordXor x.2 (firstWord (List.ofFn (options x.1))).toFin) := by
  funext x
  unfold nativeTrialXor
  rw [WordArithmeticQuantum.logicalAction_correct]
  unfold WordArithmeticQuantum.logicalState permutationState
  change embedState (trialXorFrame options) v (WordArithmeticQuantum.basis
    (firstTrialWord (w:=b) (trialRefs c)).code (firstTrialWordBits (trialRefs c)) (trialXorFrame options x)) = _
  have he : WordArithmeticQuantum.basis (firstTrialWord (w:=b) (trialRefs c)).code
      (firstTrialWordBits (trialRefs c)) (trialXorFrame options x) =
      trialXorFrame options (x.1,wordXor x.2 (firstWord (List.ofFn (options x.1))).toFin) := by
    simp only [WordArithmeticQuantum.basis,trialXorFrame,trialWordOutput]
  rw [he,embedState_apply _ (trialXorFrame_injective options)]

/-- It is the same reversible XOR on every incoming label, including labels
left dirty by a previous operation. -/
theorem nativeTrialXor_involutive (options : X → Fin c → Option (BitVec b)) :
    Function.Involutive (nativeTrialXor options) := by
  intro v
  rw [nativeTrialXor_correct,nativeTrialXor_correct]
  funext x
  simp [wordXor_cancel]

end
end PESS.QRACMPrepared
