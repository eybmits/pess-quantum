import Historical.WindowCompare
import PESS.RawCoefficientProgram
import PESS.NumericCoefficient

/-! Fixed-point evaluation of each actual half transform, including its true DC value.
The same scale on both outputs permits an exact integer comparison. The
straight-line source takes a frequency word as input and computes the complex
product by rounded geometric-factor arithmetic. -/
namespace PESS.PaperWindowFactors
open scoped BigOperators
open RawNumeric RawProgram RawNumericProgram PaperWindowHalves
variable {m q : ℕ} [NeZero q]

/-- Two extra bits allow for the final common-scale rounding. -/
def bits (p : ℕ) := p+2

def raw (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) : Pair :=
  let N := ∏ i,d i
  Pair.scale (Scalar.integer N)
    (RawNumericCoefficient.normalized (p+N.log2+1) (NeZero.pos q) d a k)

def digits (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) : PaperWindowCompare.Pair :=
  let z := (raw (bits p) d a k).rounded (bits p)
  (z.re,z.im)

private theorem profile_product (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    W (ExcessFourier.boxSum d a) k =
      ((∏ i,d i:ℕ):ℂ) * ∏ i,NormalizedGeometric.mean (ZMod.stdAddChar (a i*k)) (d i) := by
  rw [W,ExcessFourier.fourierPlus_box_profile,Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←FourierEvaluation.evaluated_digit_sum,GeometricEvaluation.evaluate_correct,NormalizedGeometric.mean_scaled]
  rfl

theorem raw_error (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    ‖RationalComplex.value (raw p d a k).value-W (ExcessFourier.boxSum d a) k‖ ≤ (1/2:ℝ)^p := by
  rw [raw,Pair.value_scale,Scalar.value_integer,RawNumericCoefficient.normalized_value,
    RationalComplex.value_scale,Int.cast_natCast,Rat.cast_natCast,profile_product,←mul_sub,
    norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (NumericCoefficient.normalized_error _ d a k) (Nat.cast_nonneg _)).trans
    (NumericCoefficient.population_precision _ p)

theorem rounded_value (p : ℕ) (x : Pair) :
    PaperWindowCompare.realize p ((x.rounded p).re,(x.rounded p).im) =
      RationalComplex.value (RationalComplex.rounded p x.value) := by
  rw [←Pair.value_rounded]
  apply Complex.ext <;>
    simp only [RationalComplex.value,Complex.add_re,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,
      Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add]
  all_goals simp [PaperWindowCompare.realize,Pair.value,Pair.rounded]

/-- Uniform absolute complex error for each half's unnormalized spectrum at
every frequency, with no division by a possibly vanishing factor. -/
theorem digits_error (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    ‖PaperWindowCompare.realize (bits p) (digits p d a k)-W (ExcessFourier.boxSum d a) k‖ ≤
      (1/2:ℝ)^p := by
  rw [digits,rounded_value]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (RationalComplex.value (raw (bits p) d a k).value) _).trans
  have h := RationalComplex.rounded_error (bits p) (raw (bits p) d a k).value
  have h' := raw_error (bits p) d a k
  rw [bits,pow_add] at h h'
  dsimp only [bits]
  linarith [show (0:ℝ)≤(1/2:ℝ)^p by positivity]

theorem two_halves {n : ℕ} (p : ℕ) (d : Fin m → ℕ) (e : Fin n → ℕ)
    (a : Fin m → ZMod q) (b : Fin n → ZMod q) :
    PaperWindowCompare.Accurate (ExcessFourier.boxSum d a) (ExcessFourier.boxSum e b)
      (digits p d a) (digits p e b) (bits p) ((1/2:ℝ)^p) :=
  fun k _ => ⟨digits_error p d a k,digits_error p e b k⟩

/-- The same integer register program can be used independently on unequal halves. -/
def program {n : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n) : Build n PairRegs :=
  let P := bits p
  let N := ∏ i,d i
  let mean := RawCoefficientProgram.normalized (P+N.log2+1) d a index
  let scaled := pairScaleConstant (Scalar.integer N) mean.result
  mean.append (scaled.append (pairRounded P scaled.result))

theorem program_correct {n : ℕ} (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin n) (v : Fin n → ℤ) (j : ℕ) (hj : v i=j) :
    (program p d a i).result.Represents ((program p d a i).code.eval v)
      ((raw (bits p) d a (j:ZMod q)).rounded (bits p)) := by
  let N := ∏ i,d i
  let mean := RawCoefficientProgram.normalized (bits p+N.log2+1) d a i
  let scaled := pairScaleConstant (Scalar.integer N) mean.result
  have hm := RawCoefficientProgram.normalized_correct (bits p+N.log2+1) d a i v j hj
  have hs := pairScaleConstant_correct (Scalar.integer N) mean.result (mean.code.eval v) _ hm
  exact (by simpa only [program,Build.append,Program.eval_append,raw,N,mean,scaled] using
    pairRounded_correct (bits p) scaled.result (scaled.code.eval (mean.code.eval v)) _ hs)

end PESS.PaperWindowFactors
