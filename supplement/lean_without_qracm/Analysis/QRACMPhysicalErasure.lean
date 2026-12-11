import Analysis.QRACMErasureRefinement

/-! The exact native recovery state and its coherent error on covered tapes. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution QuantumAngleCircuit
open WindowCappedPivot WindowCappedHalves WindowCappedTables DenseAlgorithmTape PaperWindowSearchCircuit PaperWindowTickets
open PaperWindowRecovery PaperWindowErasure PaperWindowValidated
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private local instance physicalBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)
variable (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl≤left.length) (hr : dr≤right.length)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "bits₀" => (left.length+right.length)
local notation "order₀" => tapeAddressOrder (q:=q) left right dl dr t
local notation "perm₀" => physicalOrder order₀

def rankedLeft (y : ZMod q) (i : Addr) := readAt (lread left right dl dr q) seeds y (perm₀ i)
def rankedRight (y : ZMod q) (i : Addr) := readAt (rread left right dl dr q) seeds y (perm₀ i)

variable (ell m n r : ℕ) (hq : q≤2^n)
variable [NeZero (left.length+right.length)]
local notation "copies₀" => (20*(ell+1))

def physicalBefore (x : Half q × RecoveryWorkspace Addr ell bits₀) : ℂ :=
  let L := jointRecoveryLayout (q:=q) left right dl dr t copies₀ bits₀ m n r hq
  let column := L (((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))
  jointBeforeSpectral left right dl dr t copies₀ bits₀ m n r seeds hl hr hq
    (jointNativeCleanSource left right dl dr t m n r ell) column.val

theorem physicalBefore_eq :
    physicalBefore left right dl dr t seeds hl hr ell m n r hq =
      beforeForward (key left q) (key right q) (wordName bits₀) (wordName bits₀)
        (rankedLeft left right dl dr t seeds) (rankedRight left right dl dr t seeds) ell := by
  let v : State (TapedRecoveryShape (q:=q) left right dl dr t copies₀ bits₀) := fun y =>
    QRACMSectorSource.raw left right q (y.1.1,BitVec.ofFin y.2) * plane readyTrial copies₀ y.1.2
  let w := QRACMTotalPreparation.initialWord (A:=Addr) (key left q) (key right q)
    (wordName bits₀) (wordName bits₀) ell
  have init (z : Half q) (mask : BitVec bits₀) :
      (fun xs => v ((z,xs),mask.toFin)) =
        replicate (trialInit Addr) copies₀ (fun xs => w (z,xs,mask)) :=
    (initializeTrialPlane (A:=Addr) copies₀ (QRACMSectorSource.raw left right q (z,mask))).symm
  funext x
  unfold physicalBefore
  rw [jointBeforeSpectral_nativeCleanColumn left right dl dr t m n r ell seeds hl hr hq x]
  exact congrFun (initialized_recovery left right dl dr t copies₀ bits₀ seeds hl hr v w init x.1 x.2.2) x.2.1

theorem physicalBefore_mass :
    mass (physicalBefore left right dl dr t seeds hl hr ell m n r hq) = 1 := by
  rw [physicalBefore_eq]
  exact beforeForward_mass _ _ _ _ _ _
    (wordName_injective left bits₀ (by omega)) (wordName_injective right bits₀ (by omega)) ell

omit [NeZero q] in
private theorem reindex_cover {A X : Type} (f : X → ZMod q) (rd : ZMod q → A → Option X)
    (e : A ≃ A) (h : Covered f rd) : Covered f (fun y i => rd y (e i)) := by
  intro x
  obtain ⟨i,hi⟩ := h x
  exact ⟨e.symm i,by simpa only [e.apply_symm_apply] using hi⟩

/-- On every covering tape, the complete coherent recovery with its native
inverse and cleaned ticket registers has exponentially small squared error. -/
theorem physicalBefore_error
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (cl : Covered (key left q) (readAt (lread left right dl dr q) seeds))
    (cr : Covered (key right q) (readAt (rread left right dl dr q) seeds)) :
    mass (liftLeft halfFourier (physicalBefore left right dl dr t seeds hl hr ell m n r hq) -
      idealHalf (key left q) (key right q) (plane (initial (A:=Addr)) copies₀)) ≤ (1/64:ℝ)^ell := by
  rw [physicalBefore_eq,beforeForward,QRACMTotalPreparation.initialWord_eq _ _ _ _ il ir]
  exact PaperWindowValidated.half_QFT _ _ _ _ il ir _ _
    (reindex_cover _ _ perm₀ cl) (reindex_cover _ _ perm₀ cr) ell

end
end PESS.QRACMPrepared
