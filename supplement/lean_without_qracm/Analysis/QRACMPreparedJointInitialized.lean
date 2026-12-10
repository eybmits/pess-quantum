import Analysis.QRACMPreparedJointRecovery

/-! Native preparation and cleanup of the coherent search tickets on the
same padded register as recovery and spectral loading. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumExcessExecution SearchExecution
open PaperWindowTickets PaperWindowSearchCircuit WindowCappedTables DenseAlgorithmTape

noncomputable section

set_option maxHeartbeats 1500000

private abbrev ticketBits (A : Type) [Fintype A] := Nat.log2 (16*(Nat.sqrt (Fintype.card A)+1))

variable {A : Type} [Fintype A] [Nonempty A]

/-- The two native Hadamard layers prepare the ticket and padded address
without performing or measuring a search iteration. -/
def nativeTrialInit (v : State (TicketSpace A)) : State (TicketSpace A) := fun z =>
  NativeSearchReflection.prepare A (fun addr => NativePhaseGate.binaryApply (NativeHadamard.circuit (ticketBits A))
    (fun j => v (j,addr)) z.1) z.2

omit [Nonempty A] in
theorem nativeTrialInit_eq (v : State (TicketSpace A)) :
    nativeTrialInit v = tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A) v := by
  funext x
  rcases x with ⟨j,a⟩
  change NativeSearchReflection.prepare A (fun addr => NativePhaseGate.binaryApply (NativeHadamard.circuit (ticketBits A))
    (fun k => v (k,addr)) j) a = NativeSearchReflection.uniform A (fun addr =>
      ticketUniform (A:=A) (fun k => v (k,addr)) j) a
  rw [NativeSearchReflection.prepare_correct]
  apply congrArg (fun s : State (SearchBasis A) => (NativeSearchReflection.uniform A).toLinearEquiv s a)
  funext addr
  exact congrFun (NativeHadamard.executes (ticketBits A) (fun k => v (k,addr))) j

/-- The literal native Hadamard gates charged for each initialization call. -/
def nativeTrialInitEvents (A : Type) [Fintype A] : ℕ :=
  (NativeHadamard.circuit (ticketBits A)).eventCost.card +
    (NativeHadamard.circuit (NativeSearchReflection.bits A)).eventCost.card

theorem nativeTrialInitEvents_eq (A : Type) [Fintype A] :
    nativeTrialInitEvents A = ticketBits A + NativeSearchReflection.bits A := by
  simp [nativeTrialInitEvents,NativeHadamard.circuit_events]

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t copies b m n r : ℕ)

/-- Initialize the actual registered trial tickets and addresses without
altering the shared padded label or any previously supplied workspace. -/
def jointTrialInitialize [Nonempty (RecoveryAddress (q:=q) left right dl dr t)] :
    Unitary (JointPreparedLayout (q:=q) left right dl dr t copies b m n r) :=
  let A := RecoveryAddress (q:=q) left right dl dr t
  let trial := tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A)
  liftRight (liftLeft (replicate trial copies))

/-- Include the native ticket/address Hadamards and their reversal around
recovery before transforming the shared label and applying the angle word. -/
def jointPreparedInitialized [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (p s B : ℕ) : Unitary (JointPreparedLayout (q:=q) left right dl dr t copies b m n r) :=
  let prev := jointTrialInitialize (q:=q) left right dl dr t copies b m n r
  let recover := jointRecovery left right dl dr t copies b m n r seeds hl hr hq
  (prev.comp ((recover.comp prev.inverse).comp (liftLeft (paddedSpectralLoad m n p s B r left right))))

theorem jointPreparedInitialized_reflection [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    [DecidableEq (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (p s B : ℕ) (z : JointPreparedLayout (q:=q) left right dl dr t copies b m n r)
    (v : State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)) :
    let U := jointPreparedInitialized left right dl dr t copies b m n r seeds hl hr hq p s B
    U (zeroPhase z (U.inverse v)) = sourceReflect (U (ket z)) v :=
  reflection_from_preparation (jointPreparedInitialized left right dl dr t copies b m n r seeds hl hr hq p s B) z v

end
end PESS.QRACMPrepared
