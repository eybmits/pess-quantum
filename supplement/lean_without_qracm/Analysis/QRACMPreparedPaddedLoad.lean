import Analysis.QRACMPreparedPaddedFourierUnitary
import Analysis.QRACMPreparedRotation

/-! The Fourier word and the three finite angle rotations on one padded
frequency, time, label and angle layout. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumQFT
open QuantumAngleCircuit QuantumAngleEncoding QuantumAngleWorkspace PaperWindowRecovery
open RationalComplex WindowCappedHalves

noncomputable section

set_option maxHeartbeats 1500000

private local instance paddedLoadBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {X : Type} [Fintype X]

private def angleWordLayout (r : ℕ) : ((X × Word (width r)) × Bool) ≃ X × (Word (width r) × Bool) where
  toFun x := (x.1.1,x.1.2,x.2)
  invFun x := ((x.1,x.2.1),x.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def applyAngleWord (r : ℕ) (axis : Bool) : Unitary (X × (Word (width r) × Bool)) :=
  reindex (angleWordLayout r)
    (QuantumNumericLoader.rotationUnitary axis (fun x : X × Word (width r) =>
      ((x.2.val : ℝ)-offset r)/(2:ℝ)^r))

private theorem applyAngleWord_eq (r : ℕ) (axis : Bool) (v : State (X × (Word (width r) × Bool))) :
    applyAngleWord r axis v = executeWithIndex (angleCode r axis) v := by
  funext x
  rw [applyAngleWord,reindex_apply,executeWithIndex,angleCode_executes]
  rfl

/-- The arithmetic XOR and its reverse are applied around the literal
binary angle rotation on the same angle register. -/
def angleProgramUnitary (r : ℕ) (axis : Bool) (word : X → Word (width r)) :
    Unitary (X × (Word (width r) × Bool)) :=
  let C := permutation (computeEquiv word)
  (C.comp (applyAngleWord r axis)).comp C

theorem angleProgramUnitary_eq (r : ℕ) (axis : Bool) (word : X → Word (width r))
    (v : State (X × (Word (width r) × Bool))) : angleProgramUnitary r axis word v = runAngle r axis word v := by
  change computeState word (applyAngleWord r axis (computeState word v)) =
    computeState word (executeWithIndex (angleCode r axis) (computeState word v))
  rw [applyAngleWord_eq]

private def fullAngleUnitary (r : ℕ) (a : X → Number) : Unitary (X × (Word (width r) × Bool)) :=
  let u := angleProgramUnitary r false (fun x => alphaWord r (a x))
  let v := angleProgramUnitary r true (fun x => betaWord r (a x))
  (u.comp v).comp u

private theorem fullAngleUnitary_eq (r : ℕ) (a : X → Number) (v : State (X × (Word (width r) × Bool))) :
    fullAngleUnitary r a v = runLoader r a v := by
  change angleProgramUnitary r false (fun x => alphaWord r (a x))
      (angleProgramUnitary r true (fun x => betaWord r (a x))
        (angleProgramUnitary r false (fun x => alphaWord r (a x)) v)) = _
  rw [angleProgramUnitary_eq,angleProgramUnitary_eq,angleProgramUnitary_eq]
  rfl

variable {q : ℕ} [NeZero q]

abbrev PaddedSpectralLayout (q m n r : ℕ) :=
  (Bool × FullFourierFrame q m n) × (Word (width r) × Bool)

/-- The padded mode test turns unused addresses into zero coefficients. This
keeps the input valid for the same finite-angle program on every column. -/
def paddedSpectralCoefficient (m n p s B : ℕ) (left right : List ℕ)
    (x : Bool × FullFourierFrame q m n) : Number :=
  if x.2.2.1.val<q then rationalAmplitude p s B left right (x.1,(x.2.2.1.val:ZMod q)) else RationalComplex.zero

theorem paddedSpectralCoefficient_bound (m n p s B : ℕ) (left right : List ℕ)
    (x : Bool × FullFourierFrame q m n) : NumericClipping.normSquare (paddedSpectralCoefficient m n p s B left right x)≤4/9 := by
  unfold paddedSpectralCoefficient
  split
  · exact rationalAmplitude_bounded p s B left right _
  · norm_num [NumericClipping.normSquare,RationalComplex.zero]

/-- Run the reversible padded Fourier stage and then the three finite-angle
rotations, sharing the same labeled data and retaining all scratch. -/
def paddedSpectralLoad (m n p s B r : ℕ) (left right : List ℕ) : Unitary (PaddedSpectralLayout q m n r) :=
  (liftLeft (liftRight (paddedFourierUnitary m n))).comp
    (fullAngleUnitary r (paddedSpectralCoefficient m n p s B left right))

theorem paddedSpectralLoad_apply (m n p s B r : ℕ) (left right : List ℕ)
    (v : State (PaddedSpectralLayout q m n r)) :
    paddedSpectralLoad m n p s B r left right v = runLoader r (paddedSpectralCoefficient m n p s B left right)
      (fun z => paddedFourierRun m n false (fun x => v ((z.1.1,x),z.2)) z.1.2) := by
  unfold paddedSpectralLoad
  change fullAngleUnitary r (paddedSpectralCoefficient m n p s B left right)
    (liftLeft (liftRight (paddedFourierUnitary m n)) v) = _
  rw [fullAngleUnitary_eq]
  congr 1

/-- Conjugate the zero phase by the actual joint spectral and rotation
word, on arbitrary dirty Fourier and angle registers. -/
theorem paddedSpectralLoad_reflection (m n p s B r : ℕ) (left right : List ℕ)
    (z : PaddedSpectralLayout q m n r) (v : State (PaddedSpectralLayout q m n r)) :
    paddedSpectralLoad m n p s B r left right
      (zeroPhase z ((paddedSpectralLoad m n p s B r left right).inverse v)) =
      sourceReflect (paddedSpectralLoad m n p s B r left right (ket z)) v :=
  reflection_from_preparation (paddedSpectralLoad m n p s B r left right) z v

end
end PESS.QRACMPrepared
