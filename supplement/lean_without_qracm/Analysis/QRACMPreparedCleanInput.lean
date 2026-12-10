import Analysis.QRACMPreparedJointAngle
import Analysis.QRACMSectorSource

/-! Native half-source amplitudes on the clean input columns of the joint
prepared circuit. -/
namespace PESS.QRACMPrepared

open QuantumAlg QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit QuantumAngleEncoding
open WindowCappedHalves WindowCappedPivot WindowCappedTables WindowCappedCoverage DenseAlgorithmTape SearchExecution SearchReindex
open PaperWindowTickets PaperWindowSearchCircuit PaperWindowRecovery PaperWindowValidated

noncomputable section

set_option maxHeartbeats 1500000

private local instance jointCleanBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ)

private theorem nativePack_injective : Function.Injective (QRACMSectorSource.pack left right q) := by
  intro x y he
  let w := QRACMSectorExecution.W left right q
  have hw : w≠0 := by unfold w QRACMSectorExecution.W QRACMSectorKey.width; omega
  have hm : left.length+right.length≤w := by unfold w QRACMSectorExecution.W QRACMSectorKey.width; omega
  have hq : q < 2^w := (Nat.lt_size_self q).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w QRACMSectorExecution.W QRACMSectorKey.width; omega))
  have he' := WordArithmeticQuantum.embed_injective _ _ he
  have side := congrArg (fun z => (z.1 (0:Fin 2)).getLsbD 0) he'
  have label := congrArg (fun z => z.2.1.val) he'
  have mask := congrArg (fun z => (z.1 (1:Fin 2)).toNat) he'
  change (WordArithmeticProgram.booleanWord w x.1.1).getLsbD 0 =
    (WordArithmeticProgram.booleanWord w y.1.1).getLsbD 0 at side
  change (BitVec.ofNat w x.1.2.val).toNat = (BitVec.ofNat w y.1.2.val).toNat at label
  change (BitVec.ofNat w x.2.toNat).toNat = (BitVec.ofNat w y.2.toNat).toNat at mask
  have hside : ∀ a : Bool, (WordArithmeticProgram.booleanWord w a).getLsbD 0 = a := by
    intro a
    cases a <;> simp [WordArithmeticProgram.booleanWord, Nat.pos_of_ne_zero hw]
  rw [hside,hside] at side
  have hlabel (z : ZMod q) : z.val < 2^w := z.val_lt.trans hq
  have hmask (z : BitVec (left.length+right.length)) : z.toNat < 2^w :=
    z.isLt.trans_le (Nat.pow_le_pow_right (by decide) hm)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hlabel _)] at label
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hmask _)] at mask
  exact Prod.ext (Prod.ext side (ZMod.val_injective q label)) (BitVec.eq_of_toNat_eq mask)

/-- Evaluate the actual native arithmetic output on a physical clean key
and word column, after native rank initialization. -/
def nativeLoadedHalfColumn (z : QRACMSectorSource.outShape left right q) : ℂ :=
  let w := QRACMSectorExecution.W left right q
  let P := QRACMSectorKey.program left right q w
  let out := QRACMSectorKey.outputs left right w
  WordArithmeticQuantum.NativeMatrix.withSpectator (WordArithmeticQuantum.code P out)
    (embedState (FiniteAbelianWordAction.pack P out (QRACMSectorExecution.label left right q))
      (QRACMSectorExecution.initial left right q)) (QRACMSectorSource.pack left right q z)

theorem nativeLoadedHalfColumn_eq (z : QRACMSectorSource.outShape left right q) :
    nativeLoadedHalfColumn (q:=q) left right z = QRACMSectorSource.raw left right q z := by
  unfold nativeLoadedHalfColumn
  dsimp only
  rw [QRACMSectorSource.native_rawSector,embedState_apply _ (nativePack_injective (q:=q) left right)]

variable (dl dr t m n r : ℕ)

/-- The joint clean source appends the zero trial workspaces and the actual
starting Fourier and angle registers to the native half-key column. -/
def jointNativeCleanSource [Nonempty (TapeAddress (q:=q) left right dl dr t)] (ell : ℕ)
    (z : JointPreparedLayout (q:=q) left right dl dr t (20*(ell+1)) (left.length+right.length) m n r) : ℂ :=
  let s := z.1.1.1
  let frame := z.1.1.2
  if frame.1.1.toNat<q ∧ frame.1.2=0 ∧ frame.2=FiniteAbelianUniform.init q ∧ z.1.2=(0,false) then
    nativeLoadedHalfColumn left right ((s,(frame.1.1.toNat:ZMod q)),BitVec.ofFin z.2.2) *
      plane (initial (A:=TapeAddress (q:=q) left right dl dr t)) (20*(ell+1)) z.2.1
  else 0

/-- The clean native half-source on every valid shared column is the exact
joint input used by the coherent recovery estimate. -/
theorem jointNativeCleanSource_initialWord [Nonempty (TapeAddress (q:=q) left right dl dr t)] (ell : ℕ) (hq : q≤2^n)
    (x : Half q × RecoveryWorkspace (TapeAddress (q:=q) left right dl dr t) ell (left.length+right.length)) :
    let address := jointRecoveryLayout (q:=q) left right dl dr t (20*(ell+1)) (left.length+right.length) m n r hq
      (((x.1,x.2.1),x.2.2.toFin),((0,FiniteAbelianUniform.init q),(0,false)))
    jointNativeCleanSource left right dl dr t m n r ell address.val =
      QRACMTotalPreparation.initialWord (key left q) (key right q) (wordName (left.length+right.length))
        (wordName (left.length+right.length)) ell x := by
  change jointNativeCleanSource left right dl dr t m n r ell
    (((x.1.1,((residueName n x.1.2,0),FiniteAbelianUniform.init q)),(0,false)),(x.2.1,x.2.2.toFin)) = _
  have fit : x.1.2.val<2^n := x.1.2.val_lt.trans_le hq
  simp [jointNativeCleanSource,QRACMTotalPreparation.initialWord,residueName,Nat.mod_eq_of_lt fit,
    x.1.2.val_lt,nativeLoadedHalfColumn_eq,QRACMSectorSource.raw]


/-- Every checked output in the physical trial has the original input word
when the two half keys are injective. -/
theorem nativeTrial_checked_original (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (il : Function.Injective (key left q))
    (ir : Function.Injective (key right q)) (sector : Half q)
    (x : TicketSpace (TapeAddress (q:=q) left right dl dr t)) (b : ℕ) (u : BitVec b)
    (ok : readTapeTrial left right dl dr t (tapeAddressOrder (q:=q) left right dl dr t) b seeds sector x=some u) :
    u=original (key left q) (key right q) (wordName b) (wordName b) sector := by
  unfold readTapeTrial at ok
  split at ok
  · split at ok
    · rw [readTapeAddress_correct left right dl dr t b seeds hl hr] at ok
      rcases sector with ⟨side,residue⟩
      cases side
      · exact checked_sound (key left q) (wordName b) il residue _ u ok
      · exact checked_sound (key right q) (wordName b) ir residue _ u ok
    · cases ok
  · cases ok

end
end PESS.QRACMPrepared
