import Analysis.IntegerHeadlineBudget
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Use the counted integer branch implementations on a modular prefix of
length `m`. Their ambient dimension is a runtime parameter, independent of
the length of the original input. Rounding to a block of 25 prefix bits
lets the same dyadic budget cover both branches. -/
namespace PESS.ModularWorkBudget

open IntegerHeadlineBudget

def ambient (m : ℕ) : ℕ := 32*((m+24)/25)

theorem bits (m : ℕ) : budgetBits (ambient m) = 9*((m+24)/25) := by
  unfold budgetBits ambient
  omega

theorem length_le (m : ℕ) : m ≤ ambient m := by
  unfold ambient
  omega

theorem ambient_le (m : ℕ) : ambient m ≤ 32*m := by
  unfold ambient
  omega

/-- In the budget formation there is no need to absorb a loss from floors
in the square of the visible population. -/
theorem population_le (m : ℕ) :
    (2^m : ℕ)^2 ≤ 2^(ambient m)*(2^budgetBits (ambient m))^2 := by
  rw [← pow_mul, ← pow_mul, ← pow_add, bits]
  apply Nat.pow_le_pow_right (by decide)
  unfold ambient
  omega

theorem population_small (m : ℕ) :
    (2^m : ℕ)^2 < 256*2^(ambient m)*(2^budgetBits (ambient m))^2 := by
  apply (population_le m).trans_lt
  rw [Nat.mul_assoc]
  exact lt_mul_of_one_lt_left (by positivity) (by decide)

open Polynomial

/-- An explicit natural-coefficient polynomial in the prefix length. -/
noncomputable def prefixPolynomial (P : ℕ[X]) : ℕ[X] := P.comp (32*X)

theorem polynomial_le (P : ℕ[X]) (m : ℕ) :
    P.eval (ambient m) ≤ (prefixPolynomial P).eval m := by
  simp only [prefixPolynomial,eval_comp,eval_mul,eval_X,eval_ofNat]
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simpa only [eval_add] using Nat.add_le_add hp hr
  | monomial k a =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ambient_le m) _)

/-- Prefix length is `⌊log₂ q⌋+1` even if the modulus is a power of two.
The complete rounding loss is at most the fixed factor 512. -/
theorem q_envelope (q : ℕ) (hq : 0 < q) :
    (2:ℝ)^budgetBits (ambient (q.log2+1)) ≤ 512 * (q:ℝ)^((9:ℝ)/25) := by
  have e : (budgetBits (ambient (q.log2+1)) : ℝ) ≤ 9 + (q.log2:ℝ)*(9/25) := by
    have bound : 25*budgetBits (ambient (q.log2+1)) ≤ 225 + 9*q.log2 := by
      rw [bits]; omega
    have realBound : (25:ℝ)*(budgetBits (ambient (q.log2+1)):ℝ) ≤ 225+9*(q.log2:ℝ) := by
      exact_mod_cast bound
    linarith
  have base : (2:ℝ)^q.log2 ≤ q := by exact_mod_cast Nat.log2_self_le hq.ne'
  calc
    _ = (2:ℝ)^((budgetBits (ambient (q.log2+1))):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ)^(9 + (q.log2:ℝ)*(9/25)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) e
    _ = 512 * ((2:ℝ)^q.log2)^((9:ℝ)/25) := by
      rw [Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num),Real.rpow_natCast]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) base (by norm_num)) (by norm_num)

/-- Convert a counted branch budget into the claimed runtime, retaining an
explicit polynomial and a bound on each individual execution history. -/
theorem scaled_work (P : ℕ[X]) (q : ℕ) (hq : 0 < q) :
    let m := q.log2+1
    ((P.eval (ambient m) * 2^budgetBits (ambient m) : ℕ) : ℝ) ≤
      (((512*prefixPolynomial P).eval m : ℕ) : ℝ) * (q:ℝ)^((9:ℝ)/25) := by
  dsimp only
  push_cast
  rw [eval_mul,eval_ofNat,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  calc
    _ ≤ (((prefixPolynomial P).eval (q.log2+1) : ℕ):ℝ) *
          (512*(q:ℝ)^((9:ℝ)/25)) :=
      mul_le_mul (by exact_mod_cast polynomial_le P (q.log2+1)) (q_envelope q hq)
        (by positivity) (by positivity)
    _ = _ := by ring

end PESS.ModularWorkBudget
