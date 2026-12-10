import Analysis.IntegerHeadlineBudget
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Use the counted integer branch implementations on a modular prefix of
length `m`. Choose an ambient dimension large enough for the dense-search
population bound with the tighter integer schedule. -/
namespace PESS.ModularWorkBudget

open IntegerHeadlineBudget

def ambient (m : ℕ) : ℕ := (1000*m+780)/781 + 2

theorem length_le (m : ℕ) : m ≤ ambient m := by
  unfold ambient
  omega

theorem ambient_le (m : ℕ) : ambient m ≤ 2*(m+1) := by
  unfold ambient
  omega

/-- The extra two ambient bits absorb the floor in the search budget. -/
theorem population_le (m : ℕ) :
    (2^m : ℕ)^2 ≤ 2^(ambient m)*(2^budgetBits (ambient m))^2 := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold budgetBits ambient
  omega

theorem population_small (m : ℕ) :
    (2^m : ℕ)^2 < 256*2^(ambient m)*(2^budgetBits (ambient m))^2 := by
  apply (population_le m).trans_lt
  rw [Nat.mul_assoc]
  exact lt_mul_of_one_lt_left (by positivity) (by decide)

open Polynomial

/-- An explicit natural-coefficient polynomial in the prefix length. -/
noncomputable def prefixPolynomial (P : ℕ[X]) : ℕ[X] := P.comp (2*(X+1))

theorem polynomial_le (P : ℕ[X]) (m : ℕ) :
    P.eval (ambient m) ≤ (prefixPolynomial P).eval m := by
  simp only [prefixPolynomial,eval_comp,eval_mul,eval_add,eval_X,eval_one,eval_ofNat]
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simpa only [eval_add] using Nat.add_le_add hp hr
  | monomial k a =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ambient_le m) _)

/-- Prefix length is `⌊log₂ q⌋+1` even if the modulus is a power of two.
The complete rounding loss is at most the fixed factor 1024. -/
theorem q_envelope (q : ℕ) (hq : 0 < q) :
    (2:ℝ)^budgetBits (ambient (q.log2+1)) ≤ 1024 * (q:ℝ)^((9:ℝ)/25) := by
  have e : (budgetBits (ambient (q.log2+1)) : ℝ) ≤ 10 + (q.log2:ℝ)*(9/25) := by
    have bound : 25*budgetBits (ambient (q.log2+1)) ≤ 250 + 9*q.log2 := by
      have sharp := budgetBits_le_sharp (ambient (q.log2+1))
      unfold ambient at sharp ⊢
      omega
    have realBound : (25:ℝ)*(budgetBits (ambient (q.log2+1)):ℝ) ≤ 250+9*(q.log2:ℝ) := by
      exact_mod_cast bound
    linarith
  have base : (2:ℝ)^q.log2 ≤ q := by exact_mod_cast Nat.log2_self_le hq.ne'
  calc
    _ = (2:ℝ)^((budgetBits (ambient (q.log2+1))):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ)^(10 + (q.log2:ℝ)*(9/25)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) e
    _ = 1024 * ((2:ℝ)^q.log2)^((9:ℝ)/25) := by
      rw [Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num),Real.rpow_natCast]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) base (by norm_num)) (by norm_num)

/-- Convert a counted branch budget into the claimed runtime, retaining an
explicit polynomial and a bound on each individual execution history. -/
theorem scaled_work (P : ℕ[X]) (q : ℕ) (hq : 0 < q) :
    let m := q.log2+1
    ((P.eval (ambient m) * 2^budgetBits (ambient m) : ℕ) : ℝ) ≤
      (((1024*prefixPolynomial P).eval m : ℕ) : ℝ) * (q:ℝ)^((9:ℝ)/25) := by
  dsimp only
  push_cast
  rw [eval_mul,eval_ofNat,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  calc
    _ ≤ (((prefixPolynomial P).eval (q.log2+1) : ℕ):ℝ) *
          (1024*(q:ℝ)^((9:ℝ)/25)) :=
      mul_le_mul (by exact_mod_cast polynomial_le P (q.log2+1)) (q_envelope q hq)
        (by positivity) (by positivity)
    _ = _ := by ring

end PESS.ModularWorkBudget
