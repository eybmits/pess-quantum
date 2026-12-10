import Analysis.QRACMPreparedCleanInput

/-! Native ticket initialization on the clean loaded half-source. -/
namespace PESS.QRACMPrepared

open QuantumAlg QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution
open PaperWindowTickets PaperWindowSearchCircuit WindowCappedHalves

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000


private local instance cleanTrialsBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {A : Type} [Fintype A] [Nonempty A]
private local instance readyTrialSearchCap : NeZero (searchCap A) := ⟨Nat.ne_of_gt searchCap_pos⟩


/-- The state in one ticket and the padded address register immediately
before the first controlled search stage. -/
def readyTrial : State (TicketSpace A) :=
  separate (fun _ => (Real.sqrt (searchCap A):ℂ)⁻¹) uniformSource

/-- The native ticket and padded-address Hadamards produce the intended
uniform trial plane on every sector and mask slice. -/
theorem initializeTrialPlane (copies : ℕ) (c : ℂ) :
    replicate (tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A)) copies
      (c • plane initial copies) = c • plane (readyTrial (A:=A)) copies := by
  let U := tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A)
  change (replicate U copies).toLinearEquiv (c • plane initial copies) = _
  rw [(replicate U copies).toLinearEquiv.map_smul]
  change c • replicate U copies (plane initial copies) = _
  rw [replicate_plane]
  suffices hi : U initial = readyTrial (A:=A) by rw [hi]
  unfold U initial readyTrial
  rw [tensor_apply,NativeSearchReflection.uniform_zero]
  have he : ticketUniform (A:=A) (ket 0) = fun _ => (Real.sqrt (searchCap A):ℂ)⁻¹ := uniformUnitary_zero _
  rw [he]

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t m n r : ℕ)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]

/-- At every valid joint source column the actual half reader and the native
Hadamards leave the sector amplitude times independent trial amplitudes. -/
theorem jointNativeCleanSource_ready (ell : ℕ) (hq : q≤2^n)
    (x : Half q × RecoveryWorkspace (TapeAddress (q:=q) left right dl dr t) ell (left.length+right.length)) :
    let address := jointRecoveryLayout (q:=q) left right dl dr t (20*(ell+1)) (left.length+right.length) m n r hq
      (((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))
    jointTrialInitialize (q:=q) left right dl dr t (20*(ell+1)) (left.length+right.length) m n r
      (jointNativeCleanSource left right dl dr t m n r ell) address.val =
      QRACMSectorSource.raw left right q (x.1,x.2.2) * plane readyTrial (20*(ell+1)) x.2.1 := by
  let A := TapeAddress (q:=q) left right dl dr t
  let U := tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A)
  let frame : PaddedSpectralLayout q m n r :=
    ((x.1.1,((residueName n x.1.2,0),FiniteAbelianUniform.init q)),(0,false))
  let c := QRACMSectorSource.raw left right q (x.1,x.2.2)
  change (liftRight (liftLeft (replicate U (20*(ell+1)))))
      (jointNativeCleanSource left right dl dr t m n r ell) (frame,(x.2.1,x.2.2.toFin)) = _
  rw [liftRight_apply,liftLeft_apply]
  have hx : (fun a => jointNativeCleanSource left right dl dr t m n r ell
      (frame,(a,x.2.2.toFin))) = c • plane (initial (A:=A)) (20*(ell+1)) := by
    funext a
    exact jointNativeCleanSource_initialWord left right dl dr t m n r ell hq (x.1,a,x.2.2)
  rw [hx,initializeTrialPlane]
  rfl

end
end PESS.QRACMPrepared
