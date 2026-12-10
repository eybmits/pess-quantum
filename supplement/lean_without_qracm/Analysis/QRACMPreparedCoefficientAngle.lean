import Analysis.QRACMPreparedCoefficientWord

/-! One reversible arithmetic word from the selected half factor to each
of the prescribed finite rotation angles. -/
namespace PESS.QRACMPrepared

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace
open QuantumAngleEncoding QuantumAlg AIGNative WordArithmeticProgram
open WindowCappedPivot

noncomputable section

set_option maxHeartbeats 1500000

private def encodedAngle {n : ℕ} (p : ℕ) : Bool → PairRegs n → Build n Fin
  | false,x =>
    let angle := RawAngleProgram.alphaRounded p x
    angle.append (RawLoaderProgram.offsetProgram p angle.result)
  | true,x =>
    let angle := RawAngleProgram.betaRounded p x
    angle.append (RawLoaderProgram.offsetProgram p angle.result)

private theorem encodedAngle_correct {n : ℕ} (p : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (hn : NumericClipping.normSquare a.value ≤ 4/9) :
    let C := encodedAngle p beta x
    C.code.eval v C.result = ((computedAngleWord p beta a).val:ℤ) := by
  cases beta
  · let D := RawAngleProgram.alphaRounded p x
    have hd := RawAngleProgram.alphaRounded_correct p x v a hx
    have ho := RawLoaderProgram.offsetProgram_correct p D.result (D.code.eval v)
    rw [show D.code.eval v D.result = _ from hd,RawNumericAngles.alphaRounded_value] at ho
    calc
      _ = numerator p (NumericAngles.alphaApprox p a.value)+offset p := by
        simpa only [encodedAngle,Build.append,RawProgram.Program.eval_append,D,
          QuantumAngleEncoding.numerator] using ho
      _ = _ := RawLoaderProgram.encoded_integer p _ (dyadic_angle_bounds p a.value hn).1
  · let D := RawAngleProgram.betaRounded p x
    have hd := RawAngleProgram.betaRounded_correct p x v a hx
    have ho := RawLoaderProgram.offsetProgram_correct p D.result (D.code.eval v)
    rw [show D.code.eval v D.result = _ from hd,RawNumericAngles.betaRounded_value] at ho
    calc
      _ = numerator p (NumericAngles.betaApprox p a.value)+offset p := by
        simpa only [encodedAngle,Build.append,RawProgram.Program.eval_append,D,
          QuantumAngleEncoding.numerator] using ho
      _ = _ := RawLoaderProgram.encoded_integer p _ (dyadic_angle_bounds p a.value hn).2

private theorem encodedAngle_safe {w n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (ha : PairBound b a) (hx : x.Represents v a)
    (hn : NumericClipping.normSquare a.value ≤ 4/9) (hw : angleWidth p b≤w) :
    SafeTrace w (encodedAngle p beta x).code v := by
  cases beta
  · simp only [encodedAngle,Build.append,safe_append]
    exact ⟨alphaRounded_safe p b x v a hx ha hn hw,ringOnly_safe _ (by simp) _⟩
  · simp only [encodedAngle,Build.append,safe_append]
    exact ⟨betaRounded_safe p b x v a hx ha hn hw,ringOnly_safe _ (by simp) _⟩

private theorem encodedAngle_steps {n : ℕ} (p : ℕ) (beta : Bool) (x : PairRegs n) :
    (encodedAngle p beta x).code.steps ≤ 2*p^2+32*p+29 := by
  cases beta
  · simp only [encodedAngle,Build.append,RawProgram.Program.steps_append,
      RawAngleProgram.alphaRounded_steps,RawLoaderProgram.offsetProgram,RawProgram.Program.steps]
    omega
  · simp only [encodedAngle,Build.append,RawProgram.Program.steps_append,
      RawAngleProgram.betaRounded_steps,RawLoaderProgram.offsetProgram,RawProgram.Program.steps]
    omega

/-- The selected factor, sector flag, scale, clipping and angle are one
SSA chain. The angles do not need a separate classical intermediate store. -/
def coefficientAngleBuild (S : Scalar) (p : ℕ) (beta : Bool) : Build 4 Fin :=
  let C := preparedCoefficientBuild S
  C.append (encodedAngle p beta C.result)

theorem coefficientAngleBuild_steps (S : Scalar) (p : ℕ) (beta : Bool) :
    (coefficientAngleBuild S p beta).code.steps ≤ 2*p^2+32*p+55 := by
  rw [coefficientAngleBuild,Build.append,RawProgram.Program.steps_append,preparedCoefficientBuild_steps]
  have := encodedAngle_steps p beta (preparedCoefficientBuild S).result
  omega

variable {q : ℕ} [NeZero q]

def coefficientAngleInput (p : ℕ) (left right : List ℕ) (z : Half q) : Fin 4 → ℤ :=
  preparedCoefficientInputs (rawPreparedFactor p left right z.2)
    (decide (z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2))

private theorem amplitude_disk_bound (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    NumericClipping.normSquare (rawPreparedAmplitude p s B left right z).value ≤ 4/9 := by
  rw [rawPreparedAmplitude_value]
  exact rationalAmplitude_bounded p s B left right z

theorem coefficientAngleBuild_correct (p s B r : ℕ) (beta : Bool) (left right : List ℕ) (z : Half q) :
    let C := coefficientAngleBuild (rawReciprocalScale s B) r beta
    C.code.eval (coefficientAngleInput p left right z) C.result =
      ((if beta then betaWord r (rationalAmplitude p s B left right z)
        else alphaWord r (rationalAmplitude p s B left right z)).val:ℤ) := by
  let S := rawReciprocalScale s B
  let C := preparedCoefficientBuild S
  let v := coefficientAngleInput p left right z
  have h := preparedCoefficient_at p s B left right z
  have H := encodedAngle_correct r beta C.result (C.code.eval v) _ h (amplitude_disk_bound p s B left right z)
  simpa only [coefficientAngleBuild,Build.append,RawProgram.Program.eval_append,computedAngleWord,rawPreparedAmplitude_value,S,C,v] using H

def coefficientAngleWidth (q p s r : ℕ) [NeZero q] (left right : List ℕ) : ℕ :=
  preparedCoefficientWidth q p s left right + anglePairWidth r (preparedAmplitudeBits q p s left right)

instance coefficientAngleWidth_neZero (q p s r : ℕ) [NeZero q] (left right : List ℕ) :
    NeZero (coefficientAngleWidth q p s r left right) := ⟨by
  unfold coefficientAngleWidth preparedCoefficientWidth
  omega⟩

theorem coefficientAngleBuild_safe (p s B r : ℕ) (beta : Bool) (left right : List ℕ) (z : Half q) :
    let C := coefficientAngleBuild (rawReciprocalScale s B) r beta
    SafeTrace (coefficientAngleWidth q p s r left right) C.code (coefficientAngleInput p left right z) := by
  let W := coefficientAngleWidth q p s r left right
  let S := rawReciprocalScale s B
  let C := preparedCoefficientBuild S
  let v := coefficientAngleInput p left right z
  have h := preparedCoefficient_at p s B left right z
  have hc : SafeTrace W C.code v := by
    apply preparedCoefficientBuild_safe _ _ _ (s+2) (preparedFactorBits q p left right)
    · exact rawReciprocalScale_bound s B
    · exact rawPreparedFactor_bound p left right z.2
    · unfold W coefficientAngleWidth preparedCoefficientWidth preparedAmplitudeBits
      omega
  have ha := encodedAngle_safe (w:=W) r (preparedAmplitudeBits q p s left right) beta
    C.result (C.code.eval v) _ (rawPreparedAmplitude_bound p s B left right z) h
    (amplitude_disk_bound p s B left right z) (by unfold W coefficientAngleWidth anglePairWidth; omega)
  simpa only [coefficientAngleBuild,Build.append,safe_append,S,C,v,W] using And.intro hc ha

def coefficientAngleOutputs (S : Scalar) (p w : ℕ) (beta : Bool) (h : width p≤w) :
    Fin (width p) → Fin (coefficientAngleBuild S p beta).out × Fin w :=
  fun j => ((coefficientAngleBuild S p beta).result,Fin.castLE h j)

def nativeCoefficientAngle (S : Scalar) (p w : ℕ) [NeZero w] (beta : Bool) (h : width p≤w) :=
  RawWordNative.native (coefficientAngleBuild S p beta).code (coefficientAngleOutputs S p w beta h)

theorem nativeCoefficientAngle_events (S : Scalar) (p w : ℕ) [NeZero w] (beta : Bool) (h : width p≤w) :
    (nativeCoefficientAngle S p w beta h).eventCost.card ≤
      12*(4*w+1+559*(w+1)^2*(2*p^2+32*p+55))+2*width p := by
  unfold nativeCoefficientAngle
  apply (RawWordNative.native_event_bound _ _).trans
  gcongr
  exact coefficientAngleBuild_steps S p beta

theorem nativeCoefficientAngle_value (p s B r : ℕ) (beta : Bool) (left right : List ℕ) (z : Half q) :
    let w := coefficientAngleWidth q p s r left right
    let C := coefficientAngleBuild (rawReciprocalScale s B) r beta
    let L := RawWordNative.lowered w C.code
    L.code.eval (fun j => SignedWord.encode w (coefficientAngleInput p left right z j)) (L.registers C.result) =
      BitVec.ofNat w ((if beta then betaWord r (rationalAmplitude p s B left right z)
        else alphaWord r (rationalAmplitude p s B left right z)).val) := by
  dsimp only
  rw [RawWordNative.source_output _ _ (coefficientAngleBuild_safe p s B r beta left right z),
    coefficientAngleBuild_correct p s B r beta left right z,SignedWord.encode,BitVec.ofInt_natCast]

end
end PESS.QRACMPrepared
