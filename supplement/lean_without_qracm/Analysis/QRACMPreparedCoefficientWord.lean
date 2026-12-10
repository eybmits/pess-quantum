import Analysis.QRACMPreparedAngleArithmetic

/-! Native scaling, disk clipping and sector selection before angle encoding. -/
namespace PESS.QRACMPrepared

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace
open CoefficientSafeTrace CoefficientProgramSafe WindowCappedPivot
open QuantumAlg AIGNative

noncomputable section

set_option maxHeartbeats 1500000

private def coefficientPair : PairRegs 4 := ⟨0,1,2⟩

private def zeroAfterClip (S : Scalar) : Build 4 PairRegs :=
  let mult := pairScaleConstant S coefficientPair
  let clipped := RawCoefficientProgram.clip mult.result
  (mult.append clipped).append (pairConstant clipped.out Pair.zero)

/-- The selected complex numerator pair uses the unrounded public dyadic
scale and exact integer disk test before the angle arithmetic. -/
def preparedCoefficientBuild (S : Scalar) : Build 4 PairRegs :=
  let mult := pairScaleConstant S coefficientPair
  let clipped := RawCoefficientProgram.clip mult.result
  let zero := pairConstant clipped.out Pair.zero
  let before := zeroAfterClip S
  before.append (RawCoefficientProgram.selectPair (Fin.castLE before.code.le (3 : Fin 4))
    (clipped.result.lift zero.code) before.result)

def preparedCoefficientInputs (x : Pair) (agree : Bool) : Fin 4 → ℤ :=
  ![x.re,x.im,(x.denominator:ℤ),if agree then 1 else 0]

private theorem coefficientPair_spec (x : Pair) (agree : Bool) :
    coefficientPair.Represents (preparedCoefficientInputs x agree) x := ⟨rfl,rfl,rfl⟩

theorem preparedCoefficientBuild_correct (S : Scalar) (x : Pair) (agree : Bool) :
    let C := preparedCoefficientBuild S
    C.result.Represents (C.code.eval (preparedCoefficientInputs x agree))
      (if agree then RawNumericCoefficient.clip (Pair.scale S x) else Pair.zero) := by
  let v := preparedCoefficientInputs x agree
  let mult := pairScaleConstant S coefficientPair
  let clipped := RawCoefficientProgram.clip mult.result
  let zero := pairConstant clipped.out Pair.zero
  let before := zeroAfterClip S
  let flag := Fin.castLE before.code.le (3 : Fin 4)
  have multOk := pairScaleConstant_correct S coefficientPair v x (coefficientPair_spec x agree)
  have diskOk := RawCoefficientProgram.clip_correct mult.result (mult.code.eval v) _ multOk
  have zeroOk := pairConstant_correct clipped.out Pair.zero (clipped.code.eval (mult.code.eval v))
  have selectedOk := RawCoefficientProgram.selectPair_correct flag (clipped.result.lift zero.code)
    before.result (before.code.eval v) _ Pair.zero
    (by simpa only [before,zeroAfterClip,Build.append,RawProgram.Program.eval_append,zero,mult,clipped] using
        clipped.result.lift_represents zero.code (clipped.code.eval (mult.code.eval v)) _ diskOk)
    (by simpa only [before,zeroAfterClip,Build.append,RawProgram.Program.eval_append,zero,mult,clipped] using zeroOk)
  rw [show before.code.eval v flag = v (3 : Fin 4) from RawProgram.Program.eval_prefix before.code v _] at selectedOk
  have out := selectedOk
  cases agree <;> simpa [preparedCoefficientBuild, before, flag, Build.append, RawProgram.Program.eval_append,
    v, preparedCoefficientInputs, mult, clipped,zero] using out

theorem preparedCoefficientBuild_safe (S : Scalar) (x : Pair) (agree : Bool) (b c w : ℕ)
    (hs : ScalarBound b S) (hx : PairBound c x) (hwidth : 2*(b+c)+7≤w) :
    SafeTrace w (preparedCoefficientBuild S).code (preparedCoefficientInputs x agree) := by
  let v := preparedCoefficientInputs x agree
  let mult := pairScaleConstant S coefficientPair
  let clipped := RawCoefficientProgram.clip mult.result
  let disk := clip_safe (w:=w) (b+c) mult.result (mult.code.eval v) (Pair.scale S x)
    (pairScaleConstant_correct S coefficientPair v x (coefficientPair_spec x agree))
    (pairBound_scale hs hx) hwidth
  simp only [preparedCoefficientBuild, zeroAfterClip, Build.append, safe_append, RawProgram.Program.eval_append]
  refine ⟨⟨⟨ringOnly_safe _ (by simp) _,disk⟩,ringOnly_safe _ (by simp) _⟩,ringOnly_safe _ (by simp) _⟩

theorem preparedCoefficientBuild_steps (S : Scalar) : (preparedCoefficientBuild S).code.steps=26 := by
  simp [preparedCoefficientBuild, zeroAfterClip, Build.append, RawProgram.Program.steps_append,
    pairScaleConstant_steps,RawCoefficientProgram.clip,RawCoefficientProgram.outside,
    RawCoefficientProgram.selectPair,pairConstant,RawProgram.Program.steps]

def preparedCoefficientOutputs (w : ℕ) (S : Scalar) :
    Fin (w + (w+w)) → Fin (preparedCoefficientBuild S).out × Fin w :=
  let C := preparedCoefficientBuild S
  Fin.addCases (fun j => (C.result.re,j))
    (Fin.addCases (fun j => (C.result.im,j)) (fun j => (C.result.den,j)))

def nativePreparedCoefficient (w : ℕ) [NeZero w] (S : Scalar) :=
  RawWordNative.native (preparedCoefficientBuild S).code (preparedCoefficientOutputs w S)

theorem nativePreparedCoefficient_events (w : ℕ) [NeZero w] (S : Scalar) :
    (nativePreparedCoefficient w S).eventCost.card ≤ 12*(4*w+1+14534*(w+1)^2)+6*w := by
  have h := RawWordNative.native_event_bound (preparedCoefficientBuild S).code (preparedCoefficientOutputs w S)
  rw [preparedCoefficientBuild_steps] at h
  unfold nativePreparedCoefficient
  exact h.trans_eq (by ring)


variable {q : ℕ} [NeZero q]


def preparedCoefficientWidth (q p s : ℕ) [NeZero q] (left right : List ℕ) : ℕ :=
  2*preparedAmplitudeBits q p s left right+7

instance preparedCoefficientWidth_neZero (q p s : ℕ) [NeZero q] (left right : List ℕ) :
    NeZero (preparedCoefficientWidth q p s left right) := ⟨by unfold preparedCoefficientWidth; omega⟩

/-- The arithmetic width is fixed before sampling any frequency. -/
theorem preparedCoefficient_at_safe (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    let S := rawReciprocalScale s B
    let a := rawPreparedFactor p left right z.2
    let agree := decide (z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2)
    let C := preparedCoefficientBuild S
    SafeTrace (preparedCoefficientWidth q p s left right) C.code (preparedCoefficientInputs a agree) := by
  dsimp only
  exact preparedCoefficientBuild_safe _ _ _ (s+2) (preparedFactorBits q p left right) _
    (rawReciprocalScale_bound s B) (rawPreparedFactor_bound p left right z.2) (by rfl)

/-- The selected native coefficient registers are exactly the inputs of the
compiled angle word at each frequency/sector pair. -/
theorem preparedCoefficient_at (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    let S := rawReciprocalScale s B
    let a := rawPreparedFactor p left right z.2
    let agree := decide (z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2)
    let C := preparedCoefficientBuild S
    C.result.Represents (C.code.eval (preparedCoefficientInputs a agree))
      (rawPreparedAmplitude p s B left right z) := by
  dsimp only
  rw [rawPreparedAmplitude]
  convert preparedCoefficientBuild_correct
    (rawReciprocalScale s B)
    (rawPreparedFactor p left right z.2)
    (decide (z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2)) using 1
  simp only [decide_eq_true_eq]

end
end PESS.QRACMPrepared
