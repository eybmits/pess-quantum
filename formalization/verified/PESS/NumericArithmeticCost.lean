module

public import PESS.NumericAngles

@[expose] public section

/-!
# Costed arithmetic programs for analytic constants

These programs execute the same rational calculations as the verified
approximations. The counter counts scalar arithmetic operations, including
integer multiplication/division and rational operations. Bit-level refinement
must additionally account for operand widths; this file does not identify a
rational operation with a single quantum gate.
-/

open scoped BigOperators

namespace PESS.NumericArithmeticCost

structure Execution (α : Type*) where
  result : α
  operations : ℕ

def rationalPower (x : ℚ) : ℕ → Execution ℚ
  | 0 => ⟨1, 0⟩
  | n + 1 =>
    let prev := rationalPower x n
    ⟨prev.result * x, prev.operations + 1⟩

theorem rationalPower_result (x : ℚ) (n : ℕ) : (rationalPower x n).result = x ^ n := by
  induction n with
  | zero => simp [rationalPower]
  | succ n ih => simp only [rationalPower, pow_succ, ih]

theorem rationalPower_operations (x : ℚ) (n : ℕ) : (rationalPower x n).operations = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rationalPower, ih]

/-- A literal summation program, with the two power computations charged. -/
def arctangent (x : ℚ) : ℕ → Execution ℚ
  | 0 => ⟨0, 0⟩
  | n + 1 =>
    let prev := arctangent x n
    let sign := rationalPower (-1) n
    let term := rationalPower x (2 * n + 1)
    ⟨prev.result + sign.result * term.result / (2 * n + 1 : ℕ),
      prev.operations + sign.operations + term.operations + 6⟩

theorem arctangent_result (x : ℚ) (n : ℕ) :
    (arctangent x n).result = NumericSeries.atanApprox n x := by
  induction n with
  | zero => simp [arctangent, NumericSeries.atanApprox]
  | succ n ih =>
    simp only [arctangent, rationalPower_result, ih,
      NumericSeries.atanApprox, Finset.sum_range_succ]

theorem arctangent_operations (x : ℚ) (n : ℕ) :
    (arctangent x n).operations ≤ 12 * (n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [arctangent]
  | succ n ih =>
    simp only [arctangent, rationalPower_operations]
    nlinarith

def pi (n : ℕ) : Execution ℚ :=
  let a := arctangent (1 / 5) n
  let b := arctangent (1 / 239) n
  ⟨16 * a.result - 4 * b.result, a.operations + b.operations + 3⟩

theorem pi_result (n : ℕ) : (pi n).result = NumericSeries.piApprox n := by
  simp only [pi, arctangent_result, NumericSeries.piApprox]

theorem pi_operations (n : ℕ) : (pi n).operations ≤ 27 * (n + 1) ^ 2 := by
  have h1 := arctangent_operations (1 / 5) n
  have h2 := arctangent_operations (1 / 239) n
  dsimp [pi]
  have hs : 1 ≤ (n + 1) ^ 2 := by
    have hp : 0 < (n + 1) ^ 2 := by positivity
    omega
  omega

def factorial : ℕ → Execution ℕ
  | 0 => ⟨1, 0⟩
  | n + 1 => let prev := factorial n; ⟨(n + 1) * prev.result, prev.operations + 1⟩

theorem factorial_result (n : ℕ) : (factorial n).result = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [factorial, Nat.factorial_succ, ih]

theorem factorial_operations (n : ℕ) : (factorial n).operations = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [factorial, ih]

def complexPower (x : RationalComplex.Number) : ℕ → Execution RationalComplex.Number
  | 0 => ⟨RationalComplex.one, 0⟩
  | n + 1 =>
    let prev := complexPower x n
    ⟨RationalComplex.mul prev.result x, prev.operations + 6⟩

theorem complexPower_result (x : RationalComplex.Number) (n : ℕ) :
    (complexPower x n).result = RationalComplex.power x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [complexPower, RationalComplex.power, ih]

theorem complexPower_operations (x : RationalComplex.Number) (n : ℕ) :
    (complexPower x n).operations = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [complexPower, ih]; omega

def exponential (x : RationalComplex.Number) : ℕ → Execution RationalComplex.Number
  | 0 => ⟨RationalComplex.zero, 0⟩
  | n + 1 =>
    let prev := exponential x n
    let power := complexPower x n
    let denom := factorial n
    ⟨RationalComplex.add prev.result (RationalComplex.scale (1 / (denom.result : ℚ)) power.result),
      prev.operations + power.operations + denom.operations + 6⟩

theorem exponential_value (x : RationalComplex.Number) (n : ℕ) :
    RationalComplex.value (exponential x n).result =
      NumericSeries.expApprox n (RationalComplex.value x) := by
  induction n with
  | zero => simp [exponential, NumericSeries.expApprox]
  | succ n ih =>
    simp [exponential, factorial_result, complexPower_result, ih,
      NumericSeries.expApprox, Finset.sum_range_succ, div_eq_mul_inv, mul_comm]

theorem exponential_result (x : RationalComplex.Number) (n : ℕ) :
    (exponential x n).result = NumericRoots.exponential n x := by
  apply RationalComplex.value_injective
  rw [exponential_value, NumericRoots.exponential_value]

theorem exponential_operations (x : RationalComplex.Number) (n : ℕ) :
    (exponential x n).operations ≤ 10 * (n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [exponential]
  | succ n ih =>
    simp only [exponential, complexPower_operations, factorial_operations]
    nlinarith

def character (p q r : ℕ) : Execution RationalComplex.Number :=
  let n := p + 64
  let piValue := pi n
  let z : RationalComplex.Number := (0, piValue.result * r / (16 * q))
  let expValue := exponential z n
  let out := complexPower expValue.result 32
  ⟨out.result, piValue.operations + expValue.operations + out.operations + 6⟩

theorem character_result (p q r : ℕ) :
    (character p q r).result = NumericRoots.character p q r := by
  simp only [character, complexPower_result, exponential_result, pi_result, NumericRoots.character]

theorem character_operations (p q r : ℕ) :
    (character p q r).operations ≤ 1000 * (p + 65) ^ 2 := by
  have h1 := pi_operations (p + 64)
  have h2 := exponential_operations
    (0, (pi (p + 64)).result * r / (16 * q)) (p + 64)
  simp only [character, complexPower_operations]
  have hs : 1 ≤ (p + 65) ^ 2 := by
    have hp : 0 < (p + 65) ^ 2 := by positivity
    omega
  have he : p + 64 + 1 = p + 65 := by omega
  rw [he] at h1 h2
  omega

end PESS.NumericArithmeticCost
