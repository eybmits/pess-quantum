import Analysis.QRACMPreparedRotation
import PESS.NativeLoaderExecution

/-! Native signed arithmetic for the prepared sampler's two angle words. -/
namespace PESS.QRACMPrepared

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace
open QuantumAngleEncoding QuantumAlg AIGNative WordArithmeticProgram
open WindowCappedPivot CoefficientSafeTrace PivotAccess

noncomputable section

set_option maxHeartbeats 1500000

private def rawRationalDigits (b : ℕ) (x : PaperWindowCompare.Pair) : Pair :=
  ⟨x.1,x.2,2^b,by positivity⟩

variable {q : ℕ} [NeZero q]

/-- Integer numerator and denominator representation consumed by the
existing native angle arithmetic. It uses the actual selected half. -/
def rawPreparedFactor (p : ℕ) (left right : List ℕ) (k : ZMod q) : Pair :=
  if k=0 then ⟨(2:ℤ)^left.length*(2:ℤ)^right.length-q,0,2^right.length,by positivity⟩
  else rawRationalDigits (PaperWindowFactors.bits p)
    (if selectorBit (wordDigits p left k) (wordDigits p right k) k.val then wordDigits p left k
      else wordDigits p right k)

def rawReciprocalScale (s B : ℕ) : Scalar :=
  (RawNumericAngles.upper s (Scalar.constant (1/(2*(B:ℚ))))).divideNat 4 (by decide)

private theorem rawReciprocalScale_value (s B : ℕ) :
    (rawReciprocalScale s B).value = reciprocalScale s B := by
  simp [rawReciprocalScale,RawNumericAngles.upper_value,reciprocalScale]

theorem rawReciprocalScale_bound (s B : ℕ) : ScalarBound (s+2) (rawReciprocalScale s B) := by
  let x := Scalar.constant (1/(2*(B:ℚ)))
  let u := RawNumericAngles.upper s x
  have range : u.value ≤ 1 := by
    change (RawNumericAngles.upper s x).value ≤ 1
    rw [RawNumericAngles.upper_value,show x.value = 1/(2*(B:ℚ)) from Scalar.value_constant _]
    apply (NumericSquareRoot.upper_range _ _ (by positivity) ?_).2
    by_cases h : B=0
    · simp [h]
    · apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast (show 1 ≤ 2*B by omega)
  have hnum : u.numerator.natAbs ≤ u.denominator := by
    have H := (div_le_iff₀ (show (0:ℚ) < u.denominator by exact_mod_cast u.positive)).mp range
    have H' : u.numerator ≤ (u.denominator:ℤ) := by exact_mod_cast (show (u.numerator:ℚ) ≤ u.denominator by simpa using H)
    have hp : 0 ≤ u.numerator := (RawNumericAngles.upper_numerator_pos s x).le
    exact_mod_cast (show (u.numerator.natAbs:ℤ) ≤ u.denominator by rw [Int.natAbs_of_nonneg hp]; exact H')
  change u.denominator*4 ≤ 2^(s+2) ∧ u.numerator.natAbs ≤ 2^(s+2)
  have hD : u.denominator = 2^s := rfl
  rw [hD,pow_add]
  exact ⟨le_rfl,hnum.trans (by rw [hD]; omega)⟩

def rawPreparedAmplitude (p s B : ℕ) (left right : List ℕ) (z : Half q) : Pair :=
  if z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2 then
    RawNumericCoefficient.clip
      (Pair.scale (rawReciprocalScale s B) (rawPreparedFactor p left right z.2))
  else Pair.zero

theorem rawPreparedFactor_value (p : ℕ) (left right : List ℕ) (k : ZMod q) :
    (rawPreparedFactor p left right k).value = rationalFactor p left right k := by
  by_cases h : k=0
  · simp only [rawPreparedFactor,rationalFactor,h,ite_true,Pair.value]
    push_cast
    rw [zero_div]
  · simp only [rawPreparedFactor,rationalFactor,h,ite_false,Pair.value,rawRationalDigits]
    push_cast
    rfl

theorem rawPreparedAmplitude_value (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    (rawPreparedAmplitude p s B left right z).value = rationalAmplitude p s B left right z := by
  by_cases h : z.1=PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2
  all_goals simp [rawPreparedAmplitude,rationalAmplitude,h,RawNumericCoefficient.clip_value,rawPreparedFactor_value,rawReciprocalScale_value]


/-- A public bit bound for either half factor and the special DC word. -/
def preparedFactorBits (q p : ℕ) [NeZero q] (left right : List ℕ) : ℕ :=
  PaperWindowFactors.bits p + left.length + right.length + q.log2 +
    numeratorWidth (q:=q) p left + numeratorWidth (q:=q) p right + 3

private theorem signedBits_bound {w : ℕ} (a : BitVec w) : a.toInt.natAbs ≤ 2^w := by
  have h : (2:ℤ) ^ (w-1) ≤ 2^w := pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
  exact_mod_cast (show (a.toInt.natAbs:ℤ) ≤ (2:ℤ)^w by
    rw [Int.natCast_natAbs,abs_le]
    exact ⟨(neg_le_neg h).trans (BitVec.le_toInt a),BitVec.toInt_lt.le.trans h⟩)

theorem rawPreparedFactor_bound (p : ℕ) (left right : List ℕ) (k : ZMod q) :
    PairBound (preparedFactorBits q p left right) (rawPreparedFactor p left right k) := by
  let b := preparedFactorBits q p left right
  have hden : 2^right.length ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by unfold b preparedFactorBits; omega)
  by_cases h : k=0
  · rw [rawPreparedFactor,ite_eq_left h]
    change 2^right.length ≤ 2^b ∧ (((2:ℤ)^left.length*(2:ℤ)^right.length)-(q:ℤ)).natAbs ≤ 2^b ∧ 0 ≤ 2^b
    have hq : q < 2^(q.log2+1) := (Nat.log2_lt (NeZero.ne q)).mp (by omega)
    let c := left.length + right.length + q.log2 + 1
    have hp : 2^(left.length + right.length) ≤ (2:ℕ)^c := Nat.pow_le_pow_right (by decide) (by unfold c; omega)
    have hq' := hq.le.trans (Nat.pow_le_pow_right (by decide) (show q.log2+1 ≤ c by unfold c; omega))
    refine ⟨hden, ?_, Nat.zero_le _⟩
    apply (Int.natAbs_sub_le _ _).trans
    rw [← pow_add, Int.natAbs_pow]
    change (2:ℕ)^(left.length + right.length)+q ≤ 2^b
    calc
      _ ≤ 2^c + 2^c := Nat.add_le_add hp hq'
      _ = 2^(c+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold b preparedFactorBits c; omega)
  · rw [rawPreparedFactor,ite_eq_right h]
    have fit (ws : List ℕ) (hw : numeratorWidth (q:=q) p ws ≤ b) :
        PairBound b (rawRationalDigits (PaperWindowFactors.bits p) (wordDigits p ws k)) := by
      let n := numeratorWidth (q:=q) p ws
      have hn : (SignedWord.encode n (wordDigits p ws k).1).toInt = (wordDigits p ws k).1 ∧
          (SignedWord.encode n (wordDigits p ws k).2).toInt = (wordDigits p ws k).2 :=
        PaperWindowFactorsNative.signed_numerators p (fun _ : Fin ws.length => 2) (residueWeights ws) k
      have hR := signedBits_bound (SignedWord.encode n (wordDigits p ws k).1)
      have hI := signedBits_bound (SignedWord.encode n (wordDigits p ws k).2)
      rw [hn.1] at hR
      rw [hn.2] at hI
      have hN : 2^n ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hw
      exact ⟨Nat.pow_le_pow_right (by decide) (by unfold b preparedFactorBits; omega),hR.trans hN,hI.trans hN⟩
    split_ifs
    · exact fit left (by unfold b preparedFactorBits; omega)
    · exact fit right (by unfold b preparedFactorBits; omega)

def preparedAmplitudeBits (q p s : ℕ) [NeZero q] (left right : List ℕ) : ℕ :=
  s+2 + preparedFactorBits q p left right

theorem rawPreparedAmplitude_bound (p s B : ℕ) (left right : List ℕ) (z : Half q) :
    PairBound (preparedAmplitudeBits q p s left right) (rawPreparedAmplitude p s B left right z) := by
  unfold rawPreparedAmplitude RawNumericCoefficient.clip
  split_ifs
  · exact pairBound_scale (rawReciprocalScale_bound s B) (rawPreparedFactor_bound p left right z.2)
  all_goals exact pairBound_zero _

private def pairInputs : PairRegs 3 := ⟨0,1,2⟩

def anglePairInputs (a : Pair) : Fin 3 → ℤ := ![a.re,a.im,(a.denominator:ℤ)]

private theorem pairWords_specs (a : Pair) : pairInputs.Represents (anglePairInputs a) a := by
  exact ⟨rfl,rfl,rfl⟩

private def alphaPair (p : ℕ) : Build 3 Fin :=
  let angle := RawAngleProgram.alphaRounded p pairInputs
  angle.append (RawLoaderProgram.offsetProgram p angle.result)

private def betaPair (p : ℕ) : Build 3 Fin :=
  let angle := RawAngleProgram.betaRounded p pairInputs
  angle.append (RawLoaderProgram.offsetProgram p angle.result)

def anglePairBuild (p : ℕ) (beta : Bool) : Build 3 Fin := if beta then betaPair p else alphaPair p

def computedAngleWord (p : ℕ) (beta : Bool) (x : Pair) : QuantumAngleCircuit.Word (width p) :=
  if beta then betaWord p x.value else alphaWord p x.value

theorem anglePairBuild_correct (p : ℕ) (beta : Bool) (x : Pair)
    (hn : NumericClipping.normSquare x.value ≤ 4/9) :
    (anglePairBuild p beta).code.eval (anglePairInputs x) (anglePairBuild p beta).result =
      ((computedAngleWord p beta x).val : ℤ) := by
  cases beta
  · change (alphaPair p).code.eval (anglePairInputs x) (alphaPair p).result = ((alphaWord p x.value).val:ℤ)
    have hh := RawAngleProgram.alphaRounded_correct p pairInputs (anglePairInputs x) x (pairWords_specs x)
    have he := RawLoaderProgram.offsetProgram_correct p (RawAngleProgram.alphaRounded p pairInputs).result
      ((RawAngleProgram.alphaRounded p pairInputs).code.eval (anglePairInputs x))
    rw [hh,RawNumericAngles.alphaRounded_value] at he
    calc
      _ = numerator p (NumericAngles.alphaApprox p x.value)+offset p := by
        simpa only [alphaPair,Build.append,RawProgram.Program.eval_append,QuantumAngleEncoding.numerator] using he
      _ = _ := RawLoaderProgram.encoded_integer p _ (dyadic_angle_bounds p x.value hn).1
  · change (betaPair p).code.eval (anglePairInputs x) (betaPair p).result = ((betaWord p x.value).val:ℤ)
    have hh := RawAngleProgram.betaRounded_correct p pairInputs (anglePairInputs x) x (pairWords_specs x)
    have he := RawLoaderProgram.offsetProgram_correct p (RawAngleProgram.betaRounded p pairInputs).result
      ((RawAngleProgram.betaRounded p pairInputs).code.eval (anglePairInputs x))
    rw [hh,RawNumericAngles.betaRounded_value] at he
    calc
      _ = numerator p (NumericAngles.betaApprox p x.value)+offset p := by
        simpa only [betaPair,Build.append,RawProgram.Program.eval_append,QuantumAngleEncoding.numerator] using he
      _ = _ := RawLoaderProgram.encoded_integer p _ (dyadic_angle_bounds p x.value hn).2

def anglePairWidth (p b : ℕ) : ℕ := angleWidth p b + width p

instance anglePairWidth_pos (p b : ℕ) : NeZero (anglePairWidth p b) :=
  ⟨((angleWidth_pos p b).trans_le (Nat.le_add_right _ _)).ne'⟩

theorem anglePairBuild_safe (p b : ℕ) (beta : Bool) (x : Pair) (hb : PairBound b x)
    (hn : NumericClipping.normSquare x.value ≤ 4/9) :
    SafeTrace (anglePairWidth p b) (anglePairBuild p beta).code (anglePairInputs x) := by
  have hw : angleWidth p b ≤ anglePairWidth p b := Nat.le_add_right _ _
  cases beta
  · change SafeTrace _ ((RawAngleProgram.alphaRounded p pairInputs).code.append
      (RawLoaderProgram.offsetProgram p (RawAngleProgram.alphaRounded p pairInputs).result).code) (anglePairInputs x)
    rw [safe_append]
    exact ⟨alphaRounded_safe p b pairInputs (anglePairInputs x) x (pairWords_specs x) hb hn hw,
      ringOnly_safe _ (by simp) _⟩
  · change SafeTrace _ ((RawAngleProgram.betaRounded p pairInputs).code.append
      (RawLoaderProgram.offsetProgram p (RawAngleProgram.betaRounded p pairInputs).result).code) (anglePairInputs x)
    rw [safe_append]
    exact ⟨betaRounded_safe p b pairInputs (anglePairInputs x) x (pairWords_specs x) hb hn hw,
      ringOnly_safe _ (by simp) _⟩

private def anglePairOutputs (p b : ℕ) (beta : Bool) :
    Fin (width p) → Fin (anglePairBuild p beta).out × Fin (anglePairWidth p b) :=
  fun j => ((anglePairBuild p beta).result,Fin.castLE (Nat.le_add_left _ _) j)

def nativeAnglePair (p b : ℕ) (beta : Bool) :=
  RawWordNative.native (anglePairBuild p beta).code (anglePairOutputs p b beta)

theorem anglePairBuild_steps (p : ℕ) (beta : Bool) : (anglePairBuild p beta).code.steps ≤ 2*p^2 + 32*p + 29 := by
  cases beta
  · change (alphaPair p).code.steps ≤ _
    simp only [alphaPair,Build.append,RawProgram.Program.steps_append,RawAngleProgram.alphaRounded_steps,
      RawLoaderProgram.offsetProgram,RawProgram.Program.steps]
    omega
  · change (betaPair p).code.steps ≤ _
    simp only [betaPair,Build.append,RawProgram.Program.steps_append,RawAngleProgram.betaRounded_steps,
      RawLoaderProgram.offsetProgram,RawProgram.Program.steps]
    omega

/-- Native event count of the actual arithmetic forming one angle word. -/
theorem nativeAnglePair_events (p b : ℕ) (beta : Bool) :
    (nativeAnglePair p b beta).eventCost.card ≤
      12*(3*anglePairWidth p b + 1 + 559*(anglePairWidth p b+1)^2*(2*p^2+32*p+29)) + 2*width p := by
  unfold nativeAnglePair
  apply (RawWordNative.native_event_bound _ _).trans
  gcongr
  exact anglePairBuild_steps p beta

/-- The selected native compiler output equals the bounded dyadic angle
word which feeds the applied rotation. -/
theorem nativeAnglePair_value (p b : ℕ) (beta : Bool) (x : Pair)
    (hb : PairBound b x) (hn : NumericClipping.normSquare x.value ≤ 4/9) :
    let P := (anglePairBuild p beta).code
    let L := RawWordNative.lowered (anglePairWidth p b) P
    L.code.eval (fun j => SignedWord.encode (anglePairWidth p b) (anglePairInputs x j))
      (L.registers (anglePairBuild p beta).result) =
      BitVec.ofNat (anglePairWidth p b) (computedAngleWord p beta x).val := by
  dsimp only
  rw [RawWordNative.source_output _ _ (anglePairBuild_safe p b beta x hb hn),
    anglePairBuild_correct p beta x hn, SignedWord.encode,BitVec.ofInt_natCast]


private def anglePairProjection (p b : ℕ) (beta : Bool) :=
  RawWordNative.outputBits (anglePairBuild p beta).code (anglePairOutputs p b beta)

abbrev anglePairPhysicalBits (p b : ℕ) (beta : Bool) :=
  3 * anglePairWidth p b +
    3 * (compiled (RawWordNative.lowered (anglePairWidth p b) (anglePairBuild p beta).code).code).aig.decls.size + width p

/-- The arithmetic copies the dyadic angle into the target using XOR and
returns all original coefficient registers and arithmetic scratch bits. -/
theorem nativeAnglePair_executes (p b : ℕ) (beta : Bool) (x : Pair)
    (hb : PairBound b x) (hn : NumericClipping.normSquare x.value ≤ 4/9)
    (state : BooleanCompiler.State (anglePairPhysicalBits p b beta))
    (hin : ∀ i : Fin (3 * anglePairWidth p b), BooleanCompiler.read (inputWire (by
        unfold anglePairPhysicalBits; omega) i) state =
      assignment (fun j => SignedWord.encode (anglePairWidth p b) (anglePairInputs x j)) i)
    (hclean : BooleanCompiler.CleanFrom (3 * anglePairWidth p b)
      (3 * (compiled (RawWordNative.lowered (anglePairWidth p b) (anglePairBuild p beta).code).code).aig.decls.size) state) :
    ∃ out : BooleanCompiler.State (anglePairPhysicalBits p b beta),
      (nativeAnglePair p b beta).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm out) ∧
      (∀ i, i.val < 3 * anglePairWidth p b +
          3 * (compiled (RawWordNative.lowered (anglePairWidth p b) (anglePairBuild p beta).code).code).aig.decls.size →
        BooleanCompiler.read i out = BooleanCompiler.read i state) ∧
      (∀ j : Fin (width p),
        let lowered := (RawWordNative.lowered (anglePairWidth p b) (anglePairBuild p beta).code).code
        let target := (refOutput (compiled lowered).aig
          (WordArithmeticNative.refs lowered (anglePairProjection p b beta)) j).target
        BooleanCompiler.read target out = (BooleanCompiler.read target state ^^
          (BitVec.ofNat (anglePairWidth p b) (computedAngleWord p beta x).val).getLsbD j.val)) := by
  obtain ⟨_,out,ha,hr,ho⟩ := RawWordNative.native_refines (anglePairBuild p beta).code
    (anglePairOutputs p b beta) (anglePairInputs x) (anglePairBuild_safe p b beta x hb hn) state hin hclean
  refine ⟨out,ha,hr,?_⟩
  intro j
  have hout := ho j
  rw [show (anglePairOutputs p b beta j).1 = (anglePairBuild p beta).result from rfl,
    show (anglePairOutputs p b beta j).2.val = j.val from rfl,
    anglePairBuild_correct p beta x hn, SignedWord.encode,BitVec.ofInt_natCast] at hout
  exact hout


/-- The selected angle is exactly the word read by `preparedAngleExecution`. -/
theorem nativePreparedAngle_value (p s B precision : ℕ) (beta : Bool)
    (left right : List ℕ) (z : Half q) :
    let b := preparedAmplitudeBits q p s left right
    let P := (anglePairBuild precision beta).code
    let L := RawWordNative.lowered (anglePairWidth precision b) P
    L.code.eval (fun j => SignedWord.encode (anglePairWidth precision b)
        (anglePairInputs (rawPreparedAmplitude p s B left right z) j))
      (L.registers (anglePairBuild precision beta).result) =
      BitVec.ofNat (anglePairWidth precision b)
        ((if beta then betaWord precision (rationalAmplitude p s B left right z)
          else alphaWord precision (rationalAmplitude p s B left right z)).val) := by
  have hn : NumericClipping.normSquare (rawPreparedAmplitude p s B left right z).value ≤ 4/9 := by
    rw [rawPreparedAmplitude_value]
    exact rationalAmplitude_bounded p s B left right z
  simpa only [computedAngleWord,rawPreparedAmplitude_value] using nativeAnglePair_value precision
    (preparedAmplitudeBits q p s left right) beta (rawPreparedAmplitude p s B left right z)
    (rawPreparedAmplitude_bound p s B left right z) hn

/-- Physical bits of the same lowered angle word, including its workspace
and angle controls. -/
theorem nativeAnglePair_bits (p b : ℕ) (beta : Bool) :
    anglePairPhysicalBits p b beta ≤
      3*anglePairWidth p b + 3*(3*anglePairWidth p b+1+
        559*(anglePairWidth p b+1)^2*(2*p^2+32*p+29)) + width p := by
  let width := anglePairWidth p b
  let C := (anglePairBuild p beta).code
  let L := (RawWordNative.lowered width C).code
  have steps : L.steps ≤ 13 * C.steps := RawWordLowering.lower_steps C (fun i => i)
  have cap := (Nat.mul_le_mul_left (43*(width+1)^2) steps)
  have h := (compiled_size L).trans (Nat.add_le_add_left L.cost_bound _)
  have bound : (compiled L).aig.decls.size ≤ 3*width+1+559*(width+1)^2*C.steps := by
    nlinarith only [cap,h]
  unfold anglePairPhysicalBits
  change 3*width+3*(compiled L).aig.decls.size+QuantumAngleEncoding.width p ≤ _
  gcongr
  exact bound.trans (by gcongr; exact anglePairBuild_steps p beta)

end
end PESS.QRACMPrepared
