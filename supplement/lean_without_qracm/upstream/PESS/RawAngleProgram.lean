module

public import PESS.RawNumericProgram
public import PESS.RawNumericBounds

@[expose] public section

/-! Literal shared-register integer programs for the loader-angle computation. -/

namespace PESS.RawAngleProgram

open RawProgram RawNumeric RawNumericProgram

set_option maxHeartbeats 2000000

def horizontalInput {n : ℕ} (x : PairRegs n) : Build n ScalarRegs :=
  ⟨n + 5,
    .step (.multiply x.den x.den)
      (.step (.multiply (lift x.re 1) (lift x.re 1))
        (.step (.multiply (lift x.im 2) (lift x.im 2))
          (.step (.subtract (new (n := n) (extra := 3) 0 (by omega)) (new (n := n) (extra := 3) 1 (by omega)))
            (.step (.subtract (new (n := n) (extra := 4) 3 (by omega)) (new (n := n) (extra := 4) 2 (by omega))) (.done _))))),
    ⟨new (extra := 5) 4 (by omega), new (extra := 5) 0 (by omega)⟩⟩

theorem horizontalInput_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) :
    (horizontalInput x).result.Represents ((horizontalInput x).code.eval v)
      (RawNumericAngles.horizontalInput a) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hr := x.re.isLt
  have hi := x.im.isLt
  have hd := x.den.isLt
  simp (disch := omega) [horizontalInput, ScalarRegs.Represents, Program.eval, Op.eval,
    extend, new, lift, hxr, hxi, hxd, RawNumericAngles.horizontalInput, pow_two]
  simp (disch := omega) only [ite_eq_left]

def verticalInput {n : ℕ} (x : PairRegs n) : Build n ScalarRegs :=
  ⟨n + 3,
    .step (.multiply x.den x.den)
      (.step (.multiply (lift x.im 1) (lift x.im 1))
        (.step (.subtract (new (n := n) (extra := 2) 0 (by omega)) (new (n := n) (extra := 2) 1 (by omega))) (.done _))),
    ⟨new (extra := 3) 2 (by omega), new (extra := 3) 0 (by omega)⟩⟩

theorem verticalInput_correct {n : ℕ} (x : PairRegs n) (v : Fin n → ℤ) (a : Pair)
    (hx : x.Represents v a) :
    (verticalInput x).result.Represents ((verticalInput x).code.eval v)
      (RawNumericAngles.verticalInput a) := by
  rcases hx with ⟨hxr, hxi, hxd⟩
  have hi := x.im.isLt
  have hd := x.den.isLt
  simp (disch := omega) [verticalInput, ScalarRegs.Represents, Program.eval, Op.eval,
    extend, new, lift, hxi, hxd, RawNumericAngles.verticalInput, pow_two]

def sqrtCandidates {n : ℕ} (index : Fin n) : Build n (fun m => Fin m × Fin m) :=
  ⟨n + 4,
    .step (.const 2)
      (.step (.multiply (lift index 1) (new (n := n) (extra := 1) 0 (by omega)))
        (.step (.const 1)
          (.step (.add (new (n := n) (extra := 3) 1 (by omega)) (new (n := n) (extra := 3) 2 (by omega)))
            (.done _)))),
    (new (extra := 4) 1 (by omega), new (extra := 4) 3 (by omega))⟩

theorem sqrtCandidates_correct {n : ℕ} (index : Fin n) (v : Fin n → ℤ) :
    (sqrtCandidates index).code.eval v (sqrtCandidates index).result.1 = 2 * v index ∧
    (sqrtCandidates index).code.eval v (sqrtCandidates index).result.2 = 2 * v index + 1 := by
  have hi := index.isLt
  simp (disch := omega) [sqrtCandidates, Program.eval, Op.eval, extend, new, lift, mul_comm]

def sqrtCompare {n : ℕ} (p : ℕ) (x : ScalarRegs n) (candidate : Fin n) : Build n Fin :=
  ⟨n + 5,
    .step (.multiply candidate candidate)
      (.step (.multiply (new (n := n) (extra := 1) 0 (by omega)) (lift x.den 1))
        (.step (.const (((2 : ℤ) ^ (p + 1)) ^ 2))
          (.step (.multiply (lift x.num 3) (new (n := n) (extra := 3) 2 (by omega)))
            (.step (.less (new (n := n) (extra := 4) 3 (by omega))
              (new (n := n) (extra := 4) 1 (by omega))) (.done _))))),
    new (extra := 5) 4 (by omega)⟩

theorem sqrtCompare_correct {n : ℕ} (p : ℕ) (x : ScalarRegs n) (candidate : Fin n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a) :
    (sqrtCompare p x candidate).code.eval v (sqrtCompare p x candidate).result =
      if a.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2 < (v candidate) ^ 2 * a.denominator
      then 1 else 0 := by
  rcases hx with ⟨hxn, hxd⟩
  have hn := x.num.isLt
  have hd := x.den.isLt
  have hi := candidate.isLt
  simp (disch := omega) [sqrtCompare, Program.eval, Op.eval, extend, new, lift,
    hxn, hxd, pow_two]
  simp (disch := omega) only [ite_eq_left]

def sqrtStep {n : ℕ} (p : ℕ) (x : ScalarRegs n) (index : Fin n) : Build n Fin :=
  let first := sqrtCandidates index
  let second := sqrtCompare p (x.lift first.code) first.result.2
  first.append (second.append (Build.emit (.select second.result
    (Fin.castLE second.code.le first.result.1) (Fin.castLE second.code.le first.result.2))))

theorem sqrtStep_correct {n : ℕ} (p : ℕ) (x : ScalarRegs n) (index : Fin n)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a)
    (hi : v index = (RawNumericAngles.sqrtIndex a p : ℤ)) :
    (sqrtStep p x index).code.eval v (sqrtStep p x index).result =
      (RawNumericAngles.sqrtIndex a (p + 1) : ℤ) := by
  let first := sqrtCandidates index
  let second := sqrtCompare p (x.lift first.code) first.result.2
  have h1 := sqrtCandidates_correct index v
  have h2 := sqrtCompare_correct p (x.lift first.code) first.result.2
    (first.code.eval v) a (x.lift_represents first.code v a hx)
  have h3 := Build.emit_value (.select second.result
    (Fin.castLE second.code.le first.result.1) (Fin.castLE second.code.le first.result.2))
    (second.code.eval (first.code.eval v))
  dsimp only [Op.eval] at h3
  rw [Program.eval_prefix, Program.eval_prefix, h2, h1.1, h1.2, hi] at h3
  change (sqrtStep p x index).code.eval v (sqrtStep p x index).result = _
  have he : (sqrtStep p x index).code.eval v (sqrtStep p x index).result =
      if (if a.numerator * ((2 : ℤ) ^ (p + 1)) ^ 2 <
          (2 * (RawNumericAngles.sqrtIndex a p : ℤ) + 1) ^ 2 * a.denominator then (1 : ℤ) else 0) % 2 = 1
      then 2 * (RawNumericAngles.sqrtIndex a p : ℤ)
      else 2 * (RawNumericAngles.sqrtIndex a p : ℤ) + 1 := by
    simpa only [sqrtStep, first, second, Build.append, Program.eval_append] using h3
  rw [he, RawNumericAngles.sqrtIndex]
  push_cast
  split_ifs <;> norm_num at * <;> omega

def sqrtIndex {n : ℕ} (x : ScalarRegs n) : ℕ → Build n Fin
  | 0 => Build.emit (.const 0)
  | p + 1 =>
    let first := sqrtIndex x p
    first.append (sqrtStep p (x.lift first.code) first.result)

theorem sqrtIndex_correct {n : ℕ} (x : ScalarRegs n) (p : ℕ)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a) :
    (sqrtIndex x p).code.eval v (sqrtIndex x p).result = (RawNumericAngles.sqrtIndex a p : ℤ) := by
  induction p with
  | zero => simp [sqrtIndex, Build.emit_value, Op.eval, RawNumericAngles.sqrtIndex]
  | succ p ih =>
    dsimp only [sqrtIndex, Build.append]
    rw [Program.eval_append]
    exact sqrtStep_correct p _ _ _ a (x.lift_represents _ v a hx) ih

def upperFromIndex {n : ℕ} (p : ℕ) (index : Fin n) : Build n ScalarRegs :=
  ⟨n + 3, .step (.const 1)
    (.step (.add (lift index 1) (new (n := n) (extra := 1) 0 (by omega)))
      (.step (.const ((2 : ℤ) ^ p)) (.done _))),
    ⟨new (extra := 3) 1 (by omega), new (extra := 3) 2 (by omega)⟩⟩

theorem upperFromIndex_correct {n : ℕ} (p : ℕ) (index : Fin n) (v : Fin n → ℤ)
    (a : Scalar) (hi : v index = (RawNumericAngles.sqrtIndex a p : ℤ)) :
    (upperFromIndex p index).result.Represents ((upperFromIndex p index).code.eval v)
      (RawNumericAngles.upper p a) := by
  simp (disch := omega) [upperFromIndex, ScalarRegs.Represents, Program.eval, Op.eval,
    extend, new, lift, hi, RawNumericAngles.upper]

def upper {n : ℕ} (p : ℕ) (x : ScalarRegs n) : Build n ScalarRegs :=
  let first := sqrtIndex x p
  first.append (upperFromIndex p first.result)

theorem upper_correct {n : ℕ} (p : ℕ) (x : ScalarRegs n) (v : Fin n → ℤ)
    (a : Scalar) (hx : x.Represents v a) :
    (upper p x).result.Represents ((upper p x).code.eval v) (RawNumericAngles.upper p a) := by
  dsimp only [upper, Build.append]
  rw [Program.eval_append]
  exact upperFromIndex_correct p _ _ a (sqrtIndex_correct x p v a hx)

def dividePositive {n : ℕ} (x y : ScalarRegs n) : Build n ScalarRegs :=
  ⟨n + 2, .step (.multiply x.num y.den)
    (.step (.multiply (lift x.den 1) (lift y.num 1)) (.done _)),
    ⟨new (extra := 2) 0 (by omega), new (extra := 2) 1 (by omega)⟩⟩

theorem dividePositive_correct {n : ℕ} (x y : ScalarRegs n) (v : Fin n → ℤ)
    (a b : Scalar) (hx : x.Represents v a) (hy : y.Represents v b) (hb : 0 < b.numerator) :
    (dividePositive x y).result.Represents ((dividePositive x y).code.eval v)
      (RawNumericAngles.dividePositive a b hb) := by
  rcases hx with ⟨hxn, hxd⟩
  rcases hy with ⟨hyn, hyd⟩
  simp (disch := omega) [dividePositive, ScalarRegs.Represents, Program.eval, Op.eval,
    extend, new, lift, hxn, hxd, hyn, hyd, RawNumericAngles.dividePositive,
    Int.toNat_of_nonneg hb.le]

def horizontal {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := horizontalInput x
  first.append (upper p first.result)

theorem horizontal_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (horizontal p x).result.Represents ((horizontal p x).code.eval v)
      (RawNumericAngles.horizontal p a) := by
  have h := upper_correct p (horizontalInput x).result ((horizontalInput x).code.eval v)
    (RawNumericAngles.horizontalInput a) (horizontalInput_correct x v a hx)
  simpa only [horizontal, Build.append, Program.eval_append, RawNumericAngles.horizontal] using h

def vertical {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := verticalInput x
  first.append (upper p first.result)

theorem vertical_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (vertical p x).result.Represents ((vertical p x).code.eval v)
      (RawNumericAngles.vertical p a) := by
  have h := upper_correct p (verticalInput x).result ((verticalInput x).code.eval v)
    (RawNumericAngles.verticalInput a) (verticalInput_correct x v a hx)
  simpa only [vertical, Build.append, Program.eval_append, RawNumericAngles.vertical] using h

def alphaDenominator {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := horizontal p x
  let second := vertical p (x.lift first.code)
  first.append (second.append (scalarAdd (first.result.lift second.code) second.result))

theorem alphaDenominator_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (alphaDenominator p x).result.Represents ((alphaDenominator p x).code.eval v)
      ((RawNumericAngles.horizontal p a).add (RawNumericAngles.vertical p a)) := by
  let first := horizontal p x
  let second := vertical p (x.lift first.code)
  have h1 := horizontal_correct p x v a hx
  have h2 := vertical_correct p (x.lift first.code) (first.code.eval v) a
    (x.lift_represents first.code v a hx)
  have h3 := scalarAdd_correct (first.result.lift second.code) second.result
    (second.code.eval (first.code.eval v)) (RawNumericAngles.horizontal p a)
    (RawNumericAngles.vertical p a)
    (first.result.lift_represents second.code (first.code.eval v) _ h1) h2
  simpa only [alphaDenominator, first, second, Build.append, Program.eval_append] using h3

def betaDenominator {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := vertical p x
  let second := scalarConstant first.out (Scalar.integer 1)
  first.append (second.append (scalarAdd second.result (first.result.lift second.code)))

theorem betaDenominator_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (betaDenominator p x).result.Represents ((betaDenominator p x).code.eval v)
      ((Scalar.integer 1).add (RawNumericAngles.vertical p a)) := by
  let first := vertical p x
  let second := scalarConstant first.out (Scalar.integer 1)
  have h1 := vertical_correct p x v a hx
  have h2 := scalarConstant_correct first.out (Scalar.integer 1) (first.code.eval v)
  have h3 := scalarAdd_correct second.result (first.result.lift second.code)
    (second.code.eval (first.code.eval v)) (Scalar.integer 1) (RawNumericAngles.vertical p a)
    h2 (first.result.lift_represents second.code (first.code.eval v) _ h1)
  simpa only [betaDenominator, first, second, Build.append, Program.eval_append] using h3

def realRegs {n : ℕ} (x : PairRegs n) : ScalarRegs n := ⟨x.re, x.den⟩
def imagRegs {n : ℕ} (x : PairRegs n) : ScalarRegs n := ⟨x.im, x.den⟩

def alphaInput {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := alphaDenominator p x
  first.append (dividePositive ((realRegs x).lift first.code) first.result)

theorem alphaInput_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (alphaInput p x).result.Represents ((alphaInput p x).code.eval v)
      (RawNumericAngles.alphaInput p a) := by
  let first := alphaDenominator p x
  have h1 := alphaDenominator_correct p x v a hx
  have hr : (realRegs x).Represents v (⟨a.re, a.denominator, a.positive⟩ : Scalar) := ⟨hx.1, hx.2.2⟩
  have h := dividePositive_correct ((realRegs x).lift first.code) first.result
    (first.code.eval v) ⟨a.re, a.denominator, a.positive⟩ _
    ((realRegs x).lift_represents first.code v _ hr) h1
    (RawNumericAngles.add_numerator_pos _ _
      (RawNumericAngles.upper_numerator_pos _ _) (RawNumericAngles.upper_numerator_pos _ _))
  simpa only [alphaInput, first, Build.append, Program.eval_append, RawNumericAngles.alphaInput] using h

def betaInput {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := betaDenominator p x
  first.append (dividePositive ((imagRegs x).lift first.code) first.result)

theorem betaInput_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (betaInput p x).result.Represents ((betaInput p x).code.eval v)
      (RawNumericAngles.betaInput p a) := by
  let first := betaDenominator p x
  have h1 := betaDenominator_correct p x v a hx
  have hr : (imagRegs x).Represents v (⟨a.im, a.denominator, a.positive⟩ : Scalar) := ⟨hx.2.1, hx.2.2⟩
  have h := dividePositive_correct ((imagRegs x).lift first.code) first.result
    (first.code.eval v) ⟨a.im, a.denominator, a.positive⟩ _
    ((imagRegs x).lift_represents first.code v _ hr) h1
    (RawNumericAngles.add_numerator_pos _ _ (by decide) (RawNumericAngles.upper_numerator_pos _ _))
  simpa only [betaInput, first, Build.append, Program.eval_append, RawNumericAngles.betaInput] using h

def atanTerm {n : ℕ} (x : ScalarRegs n) (k : ℕ) : Build n ScalarRegs :=
  let first := scalarPower x (2 * k + 1)
  let second := scalarConstant first.out (Scalar.integer ((-1 : ℤ) ^ k))
  let third := scalarMul second.result (first.result.lift second.code)
  let fourth := scalarDivideNat third.result (2 * k + 1)
  first.append (second.append (third.append fourth))

theorem atanTerm_correct {n : ℕ} (x : ScalarRegs n) (k : ℕ) (v : Fin n → ℤ)
    (a : Scalar) (hx : x.Represents v a) :
    (atanTerm x k).result.Represents ((atanTerm x k).code.eval v)
      (((Scalar.integer ((-1 : ℤ) ^ k)).mul (a.power (2 * k + 1))).divideNat
        (2 * k + 1) (by omega)) := by
  let first := scalarPower x (2 * k + 1)
  let second := scalarConstant first.out (Scalar.integer ((-1 : ℤ) ^ k))
  let third := scalarMul second.result (first.result.lift second.code)
  let fourth := scalarDivideNat third.result (2 * k + 1)
  have h1 := scalarPower_correct x v a hx (2 * k + 1)
  have h2 := scalarConstant_correct first.out (Scalar.integer ((-1 : ℤ) ^ k)) (first.code.eval v)
  have h3 := scalarMul_correct second.result (first.result.lift second.code)
    (second.code.eval (first.code.eval v)) (Scalar.integer ((-1 : ℤ) ^ k))
    (a.power (2 * k + 1)) h2
    (first.result.lift_represents second.code (first.code.eval v) _ h1)
  have h4 := scalarDivideNat_correct third.result
    (third.code.eval (second.code.eval (first.code.eval v))) _ h3 (2 * k + 1) (by omega)
  simpa only [atanTerm, first, second, third, Build.append, Program.eval_append] using h4

def arctangent {n : ℕ} (x : ScalarRegs n) : ℕ → Build n ScalarRegs
  | 0 => scalarConstant n (Scalar.integer 0)
  | k + 1 =>
    let first := arctangent x k
    let second := atanTerm (x.lift first.code) k
    first.append (second.append (scalarAdd (first.result.lift second.code) second.result))

theorem arctangent_correct {n : ℕ} (x : ScalarRegs n) (p : ℕ)
    (v : Fin n → ℤ) (a : Scalar) (hx : x.Represents v a) :
    (arctangent x p).result.Represents ((arctangent x p).code.eval v)
      (RawNumericAngles.arctangent a p) := by
  induction p with
  | zero => exact scalarConstant_correct n (Scalar.integer 0) v
  | succ p ih =>
    let first := arctangent x p
    let second := atanTerm (x.lift first.code) p
    have h2 := atanTerm_correct (x.lift first.code) p (first.code.eval v) a
      (x.lift_represents first.code v a hx)
    have h3 := scalarAdd_correct (first.result.lift second.code) second.result
      (second.code.eval (first.code.eval v)) (RawNumericAngles.arctangent a p) _
      (first.result.lift_represents second.code (first.code.eval v) _ ih) h2
    simpa only [arctangent, first, second, Build.append, Program.eval_append,
      RawNumericAngles.arctangent] using h3

def alpha {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := alphaInput p x
  first.append (arctangent first.result p)

theorem alpha_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (alpha p x).result.Represents ((alpha p x).code.eval v) (RawNumericAngles.alpha p a) := by
  have h := arctangent_correct (alphaInput p x).result p ((alphaInput p x).code.eval v)
    (RawNumericAngles.alphaInput p a) (alphaInput_correct p x v a hx)
  simpa only [alpha, Build.append, Program.eval_append, RawNumericAngles.alpha] using h

def beta {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n ScalarRegs :=
  let first := betaInput p x
  let second := arctangent first.result p
  let third := scalarConstant second.out (Scalar.integer (-2))
  first.append (second.append (third.append (scalarMul third.result (second.result.lift third.code))))

theorem beta_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (beta p x).result.Represents ((beta p x).code.eval v) (RawNumericAngles.beta p a) := by
  let first := betaInput p x
  let second := arctangent first.result p
  let third := scalarConstant second.out (Scalar.integer (-2))
  have h1 := betaInput_correct p x v a hx
  have h2 := arctangent_correct first.result p (first.code.eval v) (RawNumericAngles.betaInput p a) h1
  have h3 := scalarConstant_correct second.out (Scalar.integer (-2)) (second.code.eval (first.code.eval v))
  have h4 := scalarMul_correct third.result (second.result.lift third.code)
    (third.code.eval (second.code.eval (first.code.eval v))) (Scalar.integer (-2)) _ h3
    (second.result.lift_represents third.code (second.code.eval (first.code.eval v)) _ h2)
  simpa only [beta, first, second, third, Build.append, Program.eval_append, RawNumericAngles.beta] using h4

def roundNumerator {n : ℕ} (p : ℕ) (x : ScalarRegs n) : Build n Fin :=
  ⟨n + 3,
    .step (.const ((2 : ℤ) ^ p))
      (.step (.multiply (lift x.num 1) (new (n := n) (extra := 1) 0 (by omega)))
        (.step (.divide (new (n := n) (extra := 2) 1 (by omega)) (lift x.den 2)) (.done _))),
    new (extra := 3) 2 (by omega)⟩

theorem roundNumerator_correct {n : ℕ} (p : ℕ) (x : ScalarRegs n) (v : Fin n → ℤ)
    (a : Scalar) (hx : x.Represents v a) :
    (roundNumerator p x).code.eval v (roundNumerator p x).result =
      RawNumeric.roundedNumerator p a.numerator a.denominator := by
  rcases hx with ⟨hxn, hxd⟩
  have hn := x.num.isLt
  have hd := x.den.isLt
  simp (disch := omega) [roundNumerator, Program.eval, Op.eval, extend, new, lift,
    hxn, hxd, RawNumeric.roundedNumerator]

def alphaRounded {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n Fin :=
  let first := alpha p x
  first.append (roundNumerator p first.result)

def betaRounded {n : ℕ} (p : ℕ) (x : PairRegs n) : Build n Fin :=
  let first := beta p x
  first.append (roundNumerator p first.result)

theorem alphaRounded_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (alphaRounded p x).code.eval v (alphaRounded p x).result = RawNumericAngles.alphaRounded p a := by
  have h := roundNumerator_correct p (alpha p x).result ((alpha p x).code.eval v)
    (RawNumericAngles.alpha p a) (alpha_correct p x v a hx)
  simpa only [alphaRounded, Build.append, Program.eval_append, RawNumericAngles.alphaRounded] using h

theorem betaRounded_correct {n : ℕ} (p : ℕ) (x : PairRegs n) (v : Fin n → ℤ)
    (a : Pair) (hx : x.Represents v a) :
    (betaRounded p x).code.eval v (betaRounded p x).result = RawNumericAngles.betaRounded p a := by
  have h := roundNumerator_correct p (beta p x).result ((beta p x).code.eval v)
    (RawNumericAngles.beta p a) (beta_correct p x v a hx)
  simpa only [betaRounded, Build.append, Program.eval_append, RawNumericAngles.betaRounded] using h

theorem sqrtStep_steps {n : ℕ} (p : ℕ) (x : ScalarRegs n) (index : Fin n) :
    (sqrtStep p x index).code.steps = 10 := rfl

theorem sqrtIndex_steps {n : ℕ} (x : ScalarRegs n) (p : ℕ) :
    (sqrtIndex x p).code.steps = 1 + 10 * p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [sqrtIndex, Build.append, Program.steps_append, sqrtStep_steps, ih]
    omega

theorem upper_steps {n : ℕ} (p : ℕ) (x : ScalarRegs n) :
    (upper p x).code.steps = 10 * p + 4 := by
  simp only [upper, Build.append, Program.steps_append, sqrtIndex_steps,
    upperFromIndex, Program.steps]
  omega

theorem horizontal_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (horizontal p x).code.steps = 10 * p + 9 := by
  simp only [horizontal, Build.append, Program.steps_append, upper_steps,
    horizontalInput, Program.steps]
  omega

theorem vertical_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (vertical p x).code.steps = 10 * p + 7 := by
  simp only [vertical, Build.append, Program.steps_append, upper_steps,
    verticalInput, Program.steps]
  omega

theorem alphaDenominator_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (alphaDenominator p x).code.steps = 20 * p + 20 := by
  simp only [alphaDenominator, Build.append, Program.steps_append, horizontal_steps,
    vertical_steps, scalarAdd, Program.steps]
  omega

theorem betaDenominator_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (betaDenominator p x).code.steps = 10 * p + 13 := by
  simp only [betaDenominator, Build.append, Program.steps_append, vertical_steps,
    scalarConstant, scalarAdd, Program.steps]

theorem alphaInput_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (alphaInput p x).code.steps = 20 * p + 22 := by
  simp only [alphaInput, Build.append, Program.steps_append, alphaDenominator_steps,
    dividePositive, Program.steps]

theorem betaInput_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (betaInput p x).code.steps = 10 * p + 15 := by
  simp only [betaInput, Build.append, Program.steps_append, betaDenominator_steps,
    dividePositive, Program.steps]

theorem atanTerm_steps {n : ℕ} (x : ScalarRegs n) (k : ℕ) :
    (atanTerm x k).code.steps = 4 * k + 10 := by
  simp only [atanTerm, Build.append, Program.steps_append, scalarPower_steps,
    scalarConstant, scalarMul, scalarDivideNat, Program.steps]
  all_goals omega

theorem arctangent_steps {n : ℕ} (x : ScalarRegs n) (p : ℕ) :
    (arctangent x p).code.steps = 2 * p ^ 2 + 12 * p + 2 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [arctangent, Build.append, Program.steps_append, atanTerm_steps,
      scalarAdd, Program.steps, ih]
    ring

theorem alpha_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (alpha p x).code.steps = 2 * p ^ 2 + 32 * p + 24 := by
  simp only [alpha, Build.append, Program.steps_append, alphaInput_steps, arctangent_steps]
  ring

theorem beta_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (beta p x).code.steps = 2 * p ^ 2 + 22 * p + 21 := by
  simp only [beta, Build.append, Program.steps_append, betaInput_steps, arctangent_steps,
    scalarConstant, scalarMul, Program.steps]
  ring

theorem alphaRounded_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (alphaRounded p x).code.steps = 2 * p ^ 2 + 32 * p + 27 := by
  simp only [alphaRounded, Build.append, Program.steps_append, alpha_steps,
    roundNumerator, Program.steps]

theorem betaRounded_steps {n : ℕ} (p : ℕ) (x : PairRegs n) :
    (betaRounded p x).code.steps = 2 * p ^ 2 + 22 * p + 24 := by
  simp only [betaRounded, Build.append, Program.steps_append, beta_steps,
    roundNumerator, Program.steps]

end PESS.RawAngleProgram
