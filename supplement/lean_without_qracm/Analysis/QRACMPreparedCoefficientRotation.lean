import Analysis.QRACMPreparedCoefficientAngleCost
import Analysis.QRACMPreparedPaddedLoad

/-! Native coefficient-angle computation and rotation on the same angle
word, retaining arbitrary spectator and answer registers. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit QuantumAngleEncoding QuantumAngleWorkspace
open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace
open WordArithmeticProgram QuantumAlg AIGNative WindowCappedHalves

noncomputable section

set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

attribute [local irreducible] coefficientAngleBuild RawWordNative.lowered nativeCoefficientAngle

variable {q : ℕ} [NeZero q]


private def bodyAngle {q : ℕ} [NeZero q] (p s B r : ℕ) (beta : Bool) (left right : List ℕ) (z : Half q) :
    Word (width r) := (if beta then betaWord r (rationalAmplitude p s B left right z)
      else alphaWord r (rationalAmplitude p s B left right z))

private def coefficientAngleWordInput (p s r : ℕ) (left right : List ℕ) (z : Half q) :
    Fin 4 → BitVec (coefficientAngleWidth q p s r left right) :=
  fun j => SignedWord.encode _ (coefficientAngleInput p left right z j)

private abbrev loweredAngleCode (p s B r : ℕ) (beta : Bool) (left right : List ℕ) :=
  (RawWordNative.lowered (coefficientAngleWidth q p s r left right)
    (coefficientAngleBuild (rawReciprocalScale s B) r beta).code).code

private def loweredAngleOutputs (p s B r : ℕ) (beta : Bool) (left right : List ℕ) :=
  RawWordNative.outputBits (coefficientAngleBuild (rawReciprocalScale s B) r beta).code
    (coefficientAngleOutputs (rawReciprocalScale s B) r (coefficientAngleWidth q p s r left right)
      beta (width_in_coefficientAngle (q:=q) p s r left right))

private theorem outputWord_low {w n m r : ℕ} [NeZero w]
    (P : WordArithmeticProgram.Program w n m) (data : Fin n → BitVec w) (reg : Fin m)
    (fits : r≤w) (word : Word r) (val : P.eval data reg = BitVec.ofNat w word.val) :
    WordArithmeticQuantum.outputWord P (fun j => (reg,Fin.castLE fits j)) data = word := by
  have hw : word.val < 2^w := word.isLt.trans_le (Nat.pow_le_pow_right (by decide) fits)
  have he (j : Fin r) : ((P.eval data reg).getLsbD (Fin.castLE fits j).val) = (BitVec.ofFin word).getLsbD j.val := by
    rw [val, Fin.val_castLE]
    change (BitVec.ofNat w word.val).toNat.testBit j.val = word.val.testBit j.val
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]
  unfold WordArithmeticQuantum.outputWord
  simp only [he]
  exact TableWordQuantum.fromBits_word (BitVec.ofFin word)

private theorem rawAngle_word (p s B r : ℕ) (beta : Bool) (left right : List ℕ) (z : Half q) :
    WordArithmeticQuantum.outputWord (loweredAngleCode (q:=q) p s B r beta left right)
      (loweredAngleOutputs (q:=q) p s B r beta left right) (coefficientAngleWordInput p s r left right z) =
      bodyAngle p s B r beta left right z :=
  outputWord_low _ _ _ (width_in_coefficientAngle (q:=q) p s r left right) _
    (nativeCoefficientAngle_value p s B r beta left right z)

variable {J : Type} [Fintype J]

private def coefficientAngleFrame (p s r : ℕ) (left right : List ℕ) (x : Half q × (Word (width r) × J)) :=
  (coefficientAngleWordInput p s r left right x.1,(x.2.1,(x.1,x.2.2)))

omit [Fintype J] in
private theorem coefficientAngleFrame_injective (p s r : ℕ) (left right : List ℕ) :
    Function.Injective (coefficientAngleFrame (q:=q) (J:=J) p s r left right) := by
  intro x y he
  exact Prod.ext (congrArg (fun z => z.2.2.1) he)
    (Prod.ext (congrArg (fun z => z.2.1) he) (congrArg (fun z => z.2.2.2) he))

/-- The selected angle is copied into an arbitrary existing target by the
literal native arithmetic program with clean work registers. -/
def nativeCoefficientAngleXor (p s B r : ℕ) (beta : Bool) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × J))) : State (Half q × (Word (width r) × J)) :=
  fun x => WordArithmeticQuantum.logicalAction (loweredAngleCode (q:=q) p s B r beta left right)
    (loweredAngleOutputs (q:=q) p s B r beta left right)
    (embedState (coefficientAngleFrame p s r left right) v) (coefficientAngleFrame p s r left right x)

theorem nativeCoefficientAngleXor_correct (p s B r : ℕ) (beta : Bool) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × J))) :
    nativeCoefficientAngleXor p s B r beta left right v = fun x =>
      v (x.1,(wordXor x.2.1 (bodyAngle p s B r beta left right x.1),x.2.2)) := by
  funext x
  unfold nativeCoefficientAngleXor
  rw [WordArithmeticQuantum.logicalAction_correct]
  unfold WordArithmeticQuantum.logicalState permutationState
  change embedState (coefficientAngleFrame p s r left right) v (WordArithmeticQuantum.basis
    (loweredAngleCode (q:=q) p s B r beta left right) (loweredAngleOutputs (q:=q) p s B r beta left right)
    (coefficientAngleFrame p s r left right x)) = _
  have he : WordArithmeticQuantum.basis (loweredAngleCode (q:=q) p s B r beta left right)
      (loweredAngleOutputs (q:=q) p s B r beta left right) (coefficientAngleFrame p s r left right x) =
      coefficientAngleFrame p s r left right (x.1,(wordXor x.2.1 (bodyAngle p s B r beta left right x.1),x.2.2)) := by
    simp only [WordArithmeticQuantum.basis,coefficientAngleFrame,rawAngle_word]
  rw [he,embedState_apply _ (coefficientAngleFrame_injective p s r left right)]

/-- An arithmetic copy, a native encoded rotation, and the same arithmetic
copy uncomputed. The argument includes the existing angle register. -/
def nativeCoefficientRotate (p s B r : ℕ) (beta : Bool) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × Bool))) :=
  let C := nativeCoefficientAngleXor (q:=q) p s B r beta left right
  C (executeWithIndex (angleCode r beta) (C v))

theorem nativeCoefficientRotate_correct (p s B r : ℕ) (beta : Bool) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × Bool))) :
    nativeCoefficientRotate p s B r beta left right v =
      runAngle r beta (bodyAngle p s B r beta left right) v := by
  simp only [nativeCoefficientRotate,nativeCoefficientAngleXor_correct,runAngle]
  rfl

/-- The three physical coefficient compilers and rotations implement the
prepared numerical load on all states. -/
def nativeCoefficientLoad (p s B r : ℕ) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × Bool))) : State (Half q × (Word (width r) × Bool)) :=
  nativeCoefficientRotate p s B r false left right
    (nativeCoefficientRotate p s B r true left right (nativeCoefficientRotate p s B r false left right v))

theorem nativeCoefficientLoad_correct (p s B r : ℕ) (left right : List ℕ)
    (v : State (Half q × (Word (width r) × Bool))) :
    nativeCoefficientLoad p s B r left right v = preparedAngleExecution p s B r left right v := by
  simp only [nativeCoefficientLoad,nativeCoefficientRotate_correct,preparedAngleExecution]
  rfl


end
end PESS.QRACMPrepared
