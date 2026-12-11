import Analysis.QRACMPhysicalSlice

/-! The entire prepared state on the shared workspace realizes the source
used in measured amplification, up to an explicit selector relabeling. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit
open QuantumAngleEncoding QuantumAngleWorkspace QuantumPaddedExecution QuantumSourceCircuit
open WindowCappedPivot WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open PaperWindowSearchCircuit PaperWindowTickets PaperWindowRecovery PaperWindowErasure PaperWindowValidated
open PaperWindowHalves QuantumHadamard
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private local instance loadedStateBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t ell n r : ℕ) (hq : q ≤ 2^n)
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "bits₀" => (left.length+right.length)
local notation "copies₀" => (20*(ell+1))
local notation "Work" => RecoveryWorkspace Addr ell bits₀
local notation "ang₀" => QuantumAngleCircuit.Word (width r) × Bool

variable [Nonempty (TapeAddress (q:=q) left right dl dr t)] [NeZero (left.length+right.length)]
variable (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl ≤ left.length) (hr : dr ≤ right.length)
variable (k p B : ℕ)
local notation "time₀" => coherentTimeBits n k
local notation "source₀" => jointNativeCleanSource (q:=q) left right dl dr t time₀ n r ell
local notation "before₀" => physicalBefore left right dl dr t seeds hl hr ell time₀ n r hq
local notation "scale₀" => (r+(bits₀+3))
local notation "run₀" => jointPreparedInitialized left right dl dr t copies₀ bits₀ time₀ n r seeds hl hr hq p scale₀ B


local notation "logical₀" => WithFlag q (ForwardScratch n k × Work)
local notation "physical₀" => JointPreparedLayout (q:=q) left right dl dr t copies₀ bits₀ time₀ n r
local notation "reset₀" => reset (q:=q) (PaperWindowCompare.choose (wordDigits p left) (wordDigits p right))

/-- The measured source includes the selector reset. The inverse reset in
the layout accounts for it while retaining both selector and flag wires. -/
def loadedColumn (x : logical₀) : physical₀ :=
  let z := (reset₀).symm x.1
  let d := x.2.1
  ((paddedFrequencyColumn time₀ n d.2 d.1 true z.1,(0,z.2)),(x.2.2.1,x.2.2.2.toFin))

omit [Nonempty (TapeAddress (q:=q) left right dl dr t)] [NeZero (left.length+right.length)] in
theorem loadedColumn_injective :
    Function.Injective (loadedColumn (q:=q) left right dl dr t ell n r k p) := by
  intro x y he
  let R : (Half q × Bool) ≃ (Half q × Bool) := reset₀
  have side : (R.symm x.1).1.1 = (R.symm y.1).1.1 :=
    congrArg (fun z => z.1.1.1) he
  have mode : (R.symm x.1).1.2.val = (R.symm y.1).1.2.val :=
    congrArg (fun z => z.1.1.2.2.1.val) he
  have bit : (R.symm x.1).2 = (R.symm y.1).2 :=
    congrArg (fun z => z.1.2.2) he
  exact Prod.ext (R.symm.injective (Prod.ext (Prod.ext side (ZMod.val_injective q mode)) bit))
    (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.2.1.2) he) (congrArg (fun z => z.1.1.2.1.1) he))
      (Prod.ext (congrArg (fun z => z.2.1) he) (congrArg (fun z => BitVec.ofFin z.2.2) he)))

/-- The equality holds on the full frame, including invalid Fourier
addresses, dirty angle words and every recovery workspace. -/
theorem jointPreparedInitialized_eq_embed :
    run₀ source₀ =
      embedState (loadedColumn left right dl dr t ell n r k p)
        (rotatedFrequency left right p r B (paddedNativeForward n k before₀)) := by
  apply eq_embed_of_mass _ (loadedColumn_injective left right dl dr t ell n r k p)
  · intro x
    let R : (Half q × Bool) ≃ (Half q × Bool) := reset₀
    let z := R.symm x.1
    have H := congrFun (jointLoaded_slice left right dl dr t ell n r hq seeds hl hr k p B x.2.1 x.2.2)
      (z.1,0,z.2)
    simp only [zeroAngle,ite_true] at H
    exact H
  · rw [Unitary.mass_preserved,rotatedFrequency_mass,paddedNativeForward_eq _ _ hq,
      forwardPrepared_mass _ _ hq,physicalBefore_mass,
      jointNativeCleanSource_eq_embed left right dl dr t ell time₀ n r hq,
      embedState_mass _ (cleanRecoveryColumn_injective left right dl dr t ell time₀ n r hq)]
    exact QRACMTotalPreparation.initialWord_mass _ _ _ _
      (wordName_injective left bits₀ (by omega)) (wordName_injective right bits₀ (by omega)) ell

end
end PESS.QRACMPrepared
