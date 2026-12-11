import Analysis.QRACMPhysicalSupport
import Analysis.QRACMPreparedAngleReadout

/-! The shared recovery and Fourier workspace feeds the actual coefficient
word on each frequency, with no restriction on the table tape or the guess. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit
open QuantumAngleEncoding QuantumAngleWorkspace QuantumPaddedExecution QuantumSourceCircuit
open WindowCappedPivot WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open PaperWindowSearchCircuit PaperWindowTickets PaperWindowRecovery PaperWindowErasure PaperWindowValidated
open PaperWindowHalves QuantumHadamard
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private local instance jointStateBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t ell n r : ℕ) (hq : q ≤ 2^n)
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "bits₀" => (left.length+right.length)
local notation "copies₀" => (20*(ell+1))
local notation "Work" => RecoveryWorkspace Addr ell bits₀
local notation "ang₀" => QuantumAngleCircuit.Word (width r) × Bool

theorem cleanRecovery_slice (m : ℕ) (u : State (Half q × Work)) (j : Bool)
    (w : Work) (a : ang₀) :
    (fun x => embedState (cleanRecoveryColumn left right dl dr t ell m n r hq) u
      (((j,x),a),(w.1,w.2.toFin))) =
      if a = (0,false) then paddedFourierInput m n (fun z => u ((j,z),w)) else 0 := by
  classical
  let e := cleanRecoveryColumn left right dl dr t ell m n r hq
  funext x
  by_cases h : ∃ z : ZMod q, x.1.1 = residueName n z ∧ x.1.2 = 0 ∧
      x.2 = FiniteAbelianUniform.init q ∧ a = (0,false)
  · obtain ⟨z,hz,ht,hf,ha⟩ := h
    have hc : (((j,x),a),(w.1,w.2.toFin)) = e ((j,z),w) := by
      have ex : x = ((residueName n z,0),FiniteAbelianUniform.init q) :=
        Prod.ext (Prod.ext hz ht) hf
      rw [ex,ha]
      rfl
    rw [hc,embedState_apply _ (cleanRecoveryColumn_injective left right dl dr t ell m n r hq)]
    simp [ha,paddedFourierInput,hz,ht,hf,(residueName_injective n hq).eq_iff]
  · have out : ∀ y, e y ≠ (((j,x),a),(w.1,w.2.toFin)) := by
      intro y eq
      apply h
      refine ⟨y.1.2,?_,?_,?_,?_⟩
      · exact congrArg (fun z => z.1.1.2.1.1) eq.symm
      · exact congrArg (fun z => z.1.1.2.1.2) eq.symm
      · exact congrArg (fun z => z.1.1.2.2) eq.symm
      · exact congrArg (fun z => z.1.2) eq.symm
    rw [embedState_outside e u _ out]
    by_cases ha : a = (0,false)
    · rw [ite_eq_left ha,paddedFourierInput]
      split
      · rename_i hx
        symm
        exact Finset.sum_eq_zero fun z _ => ite_eq_right (fun hz => h ⟨z,hz,hx.1,hx.2,ha⟩)
      · rfl
    · rw [ite_eq_right ha]
      rfl

variable [Nonempty (TapeAddress (q:=q) left right dl dr t)] [NeZero (left.length+right.length)]
variable (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl ≤ left.length) (hr : dr ≤ right.length)
variable (k p B : ℕ)
local notation "time₀" => coherentTimeBits n k
local notation "source₀" => jointNativeCleanSource (q:=q) left right dl dr t time₀ n r ell
local notation "before₀" => physicalBefore left right dl dr t seeds hl hr ell time₀ n r hq
local notation "scale₀" => (r+(bits₀+3))
local notation "run₀" => jointPreparedInitialized left right dl dr t copies₀ bits₀ time₀ n r seeds hl hr hq p scale₀ B

theorem jointLoaded_slice (d : ForwardScratch n k) (w : Work) :
    (fun z : Half q × (ang₀) => run₀ source₀
      ((paddedFrequencyColumn time₀ n d.2 d.1 true z.1,z.2),(w.1,w.2.toFin))) =
    zeroAngle (QuantumNumericLoader.unitary r (rationalAmplitude p scale₀ B left right)
      (fun z : Half q × Bool => appendFlag (paddedNativeForward n k before₀) (z,d,w))) := by
  rw [jointPreparedInitialized_coefficientCircuit left right dl dr t copies₀ bits₀ time₀ n r seeds hl hr hq
    p scale₀ B d.2 d.1 true ((w.1,w.2.toFin)) source₀]
  rw [jointBeforeSpectral_eq_embed left right dl dr t ell time₀ n r hq seeds hl hr,
    nativeCoefficientLoad_correct,← preparedAngleExecution_zero]
  congr 1
  funext z
  rw [cleanRecovery_slice left right dl dr t ell n r hq time₀ before₀ z.1.1 w z.2]
  have zero : paddedFourierRun (q:=q) time₀ n false 0 = 0 :=
    (paddedFourierUnitary (q:=q) time₀ n).toLinearEquiv.map_zero
  rcases z with ⟨j,a,b⟩
  by_cases ha : a = 0 <;> cases b <;> simp only [zeroAngle,appendFlag,ha,Prod.mk.injEq,
    and_self,true_and,false_and,Bool.true_eq_false,ite_true,ite_false,zero,Pi.zero_apply]
  rfl

end
end PESS.QRACMPrepared
