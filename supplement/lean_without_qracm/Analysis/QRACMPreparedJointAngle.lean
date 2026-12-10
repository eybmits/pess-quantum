import Analysis.QRACMPreparedJointInitialized
import Analysis.QRACMPreparedCoefficientRotation

/-! Read the actual coefficient circuits on the valid padded frequency
columns of the same workspace used by recovery and the Fourier unitary. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit
open QuantumAngleCircuit QuantumAngleEncoding QuantumAngleWorkspace WindowCappedHalves
open RationalComplex WindowCappedTables DenseAlgorithmTape QuantumHadamard

noncomputable section

set_option maxHeartbeats 1500000

private local instance jointAngleBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {X Y : Type}

private def restrictAngle {w : ℕ} (f : X → Y) (v : State (Y × (Word w × Bool))) :
    State (X × (Word w × Bool)) := fun x => v (f x.1,x.2)

private theorem restrictAngle_run (r : ℕ) (axis : Bool) (f : X → Y)
    (a : Y → Word (width r)) (v : State (Y × (Word (width r) × Bool))) :
    restrictAngle f (runAngle r axis a v) = runAngle r axis (a ∘ f) (restrictAngle f v) := rfl

private theorem restrictAngle_load (r : ℕ) (f : X → Y)
    (a : Y → Number) (v : State (Y × (Word (width r) × Bool))) :
    restrictAngle f (runLoader r a v) = runLoader r (a ∘ f) (restrictAngle f v) := by
  simp only [runLoader,restrictAngle_run,Function.comp_def]

variable {q : ℕ} [NeZero q]

/-- Fix the Fourier spectator registers while retaining the full labeled
frequency and target-angle words. -/
def paddedFrequencyColumn (m n : ℕ) (name : BitVec n) (time : ZMod (2^m)) (uniformFlag : Bool)
    (h : Half q) : Bool × FullFourierFrame q m n :=
  (h.1,((name,time),(prefixIndex (sourceDimension_bounds q).1 h.2,uniformFlag)))

private theorem frequencyColumn_coefficient (m n p s B : ℕ) (left right : List ℕ)
    (name : BitVec n) (time : ZMod (2^m)) (uniformFlag : Bool) :
    paddedSpectralCoefficient (q:=q) m n p s B left right ∘ paddedFrequencyColumn m n name time uniformFlag =
      rationalAmplitude (q:=q) p s B left right := by
  funext h
  simp [paddedSpectralCoefficient,paddedFrequencyColumn,prefixIndex,h.2.val_lt]

/-- The arithmetic outputs of the actual native coefficient circuit are
used by all three angle rotations in the padded spectral stage. This
identity holds for arbitrary initialized or dirty angle target words. -/
theorem paddedSpectralLoad_coefficientCircuit (m n p s B r : ℕ) (left right : List ℕ)
    (name : BitVec n) (time : ZMod (2^m)) (uniformFlag : Bool)
    (v : State (PaddedSpectralLayout q m n r)) :
    (fun z : Half q × (Word (width r) × Bool) => paddedSpectralLoad m n p s B r left right v
      (paddedFrequencyColumn m n name time uniformFlag z.1,z.2)) =
      nativeCoefficientLoad p s B r left right (fun z : Half q × (Word (width r) × Bool) =>
        paddedFourierRun m n false (fun x => v ((z.1.1,x),z.2)) (paddedFrequencyColumn m n name time uniformFlag z.1).2) := by
  rw [paddedSpectralLoad_apply,nativeCoefficientLoad_correct]
  change restrictAngle (paddedFrequencyColumn m n name time uniformFlag)
    (runLoader r (paddedSpectralCoefficient m n p s B left right) _) = _
  rw [restrictAngle_load,frequencyColumn_coefficient]
  rfl


variable (left right : List ℕ) (dl dr t copies b m n r : ℕ)

/-- The state after native search, validated XOR, reverse search and ticket
cleanup, with the original label and angle registers still available. -/
def jointBeforeSpectral [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (v : State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)) :
    State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r) :=
  let init := jointTrialInitialize (q:=q) left right dl dr t copies b m n r
  init.inverse (jointRecovery left right dl dr t copies b m n r seeds hl hr hq (init v))

/-- The valid data columns of the shared recovery/Fourier preparation feed
the actual native coefficient compiler and all three rotation words. -/
theorem jointPreparedInitialized_coefficientCircuit [NeZero b] [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (hq : q≤2^n)
    (p s B : ℕ) (name : BitVec n) (time : ZMod (2^m)) (uniformFlag : Bool)
    (tail : RecoveryTail (q:=q) left right dl dr t copies b)
    (v : State (JointPreparedLayout (q:=q) left right dl dr t copies b m n r)) :
    let recovered := jointBeforeSpectral left right dl dr t copies b m n r seeds hl hr hq v
    (fun z : Half q × (Word (width r) × Bool) => jointPreparedInitialized left right dl dr t copies b m n r
      seeds hl hr hq p s B v ((paddedFrequencyColumn m n name time uniformFlag z.1,z.2),tail)) =
      nativeCoefficientLoad p s B r left right (fun z : Half q × (Word (width r) × Bool) =>
        paddedFourierRun m n false (fun x => recovered (((z.1.1,x),z.2),tail))
          (paddedFrequencyColumn m n name time uniformFlag z.1).2) := by
  change (fun z : Half q × (Word (width r) × Bool) => paddedSpectralLoad m n p s B r left right
      (fun a => jointBeforeSpectral left right dl dr t copies b m n r seeds hl hr hq v (a,tail))
      (paddedFrequencyColumn m n name time uniformFlag z.1,z.2)) = _
  exact paddedSpectralLoad_coefficientCircuit m n p s B r left right name time uniformFlag _

end
end PESS.QRACMPrepared
