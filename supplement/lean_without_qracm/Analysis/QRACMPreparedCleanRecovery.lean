import Analysis.QRACMPreparedCleanTrials

/-! Valid residue columns of the joint native recovery. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumAngleEncoding QuantumAngleCircuit
open DenseAlgorithmTape WindowCappedTables WindowCappedHalves PaperWindowTickets PaperWindowSearchCircuit

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private local instance cleanRecoveryBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t copies b m n r : ℕ)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)] [NeZero b]

/-- Fix the Fourier and coefficient spectators in a valid physical column.
The applied operation is exactly the native taped recovery on that slice. -/
theorem jointRecovery_validColumn (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (v : State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r))
    (x : TapedRecoveryShape (q:=q) left right dl dr t copies b)
    (spectators : (ZMod (2^m) × FiniteAbelianUniform.Register q) × (Word (width r) × Bool)) :
    let L := jointRecoveryLayout (q:=q) left right dl dr t copies b m n r hq
    jointRecovery left right dl dr t copies b m n r seeds hl hr hq v (L (x,spectators)).val =
      nativeTapedRecovery left right dl dr t copies b seeds (fun y => v (L (y,spectators)).val) x := by
  classical
  let L := jointRecoveryLayout (q:=q) left right dl dr t copies b m n r hq
  let e := (Equiv.sumCongr L (Equiv.refl _)).trans
    (Equiv.sumCompl (jointResidueValid left right dl dr t copies b m n r))
  change reindex e _ v (e (Sum.inl (x,spectators))) = _
  rw [reindex_apply,e.symm_apply_apply]
  rfl

variable (ell : ℕ)

/-- The state handed to the native Fourier stage on each valid clean
column is exactly the native mixed-radix decoder with the actual half
amplitudes and trial initialization, followed by ticket cleanup. -/
theorem jointBeforeSpectral_nativeCleanColumn [NeZero (left.length+right.length)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (x : Half q × RecoveryWorkspace (TapeAddress (q:=q) left right dl dr t) ell (left.length+right.length)) :
    let copies := 20*(ell+1)
    let b := left.length+right.length
    let L := jointRecoveryLayout (q:=q) left right dl dr t copies b m n r hq
    let column := L (((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))
    let U := replicate (tensor (ticketUniform (A:=TapeAddress (q:=q) left right dl dr t))
      (NativeSearchReflection.uniform (TapeAddress (q:=q) left right dl dr t))) copies
    let w : State (TapedRecoveryShape (q:=q) left right dl dr t copies b) := fun y =>
      QRACMSectorSource.raw left right q (y.1.1,BitVec.ofFin y.2) * plane readyTrial copies y.1.2
    jointBeforeSpectral left right dl dr t copies b m n r seeds hl hr hq
      (jointNativeCleanSource left right dl dr t m n r ell) column.val =
      U.inverse (fun ys => nativeTapedRecovery left right dl dr t copies b seeds w ((x.1,ys),x.2.2.toFin)) x.2.1 := by
  let k := 20*(ell+1)
  let bits := left.length+right.length
  let A := TapeAddress (q:=q) left right dl dr t
  let L := jointRecoveryLayout (q:=q) left right dl dr t k bits m n r hq
  let spec : (ZMod (2^m) × FiniteAbelianUniform.Register q) × (Word (width r) × Bool) :=
    ((0,FiniteAbelianUniform.init q),(0,false))
  let U := replicate (tensor (ticketUniform (A:=A)) (NativeSearchReflection.uniform A)) k
  let source := jointNativeCleanSource (q:=q) left right dl dr t m n r ell
  let init := jointTrialInitialize (q:=q) left right dl dr t k bits m n r
  change U.inverse (fun ys => jointRecovery left right dl dr t k bits m n r seeds hl hr hq (init source)
    (L (((x.1,ys),x.2.2.toFin),spec)).val) x.2.1 = _
  have he : (fun y => init source (L (y,spec)).val) = fun y : TapedRecoveryShape (q:=q) left right dl dr t k bits =>
      QRACMSectorSource.raw left right q (y.1.1,BitVec.ofFin y.2) * plane readyTrial k y.1.2 := by
    funext y
    exact jointNativeCleanSource_ready left right dl dr t m n r ell hq (y.1.1,y.1.2,BitVec.ofFin y.2)
  apply congrArg (fun v : State (Fin k → TicketSpace A) => U.inverse v x.2.1)
  funext ys
  refine (jointRecovery_validColumn (q:=q) left right dl dr t k bits m n r seeds hl hr hq
    (init source) ((x.1,ys),x.2.2.toFin) spec).trans ?_
  rw [he]

end
end PESS.QRACMPrepared
