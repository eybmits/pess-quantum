import Analysis.IntegerHeadlineBudget
import Mathlib.Algebra.Order.Floor.Div

/-! A deficit threshold computed only from the visible core population and
the original dimension. The actual excess is used to prove success, never
to choose how many addresses the algorithm will draw. -/
namespace PESS.IntegerHeadlineThreshold

open IntegerHeadlineBudget

def block (n m : ℕ) := min m (2 * budgetBits n)
def ratioCap (n : ℕ) := (64 * (2*n+1)^2) * 2^((n+1)/2 - budgetBits n)
def threshold (n m : ℕ) :=
  let V := ratioCap n
  max ((2^m)^2 ⌈/⌉ (V^2 * 2^block n m)) ((2^m) ⌈/⌉ V)

theorem usable (n m : ℕ) :
    0 < threshold n m ∧
    (2^m)^2 ≤ (ratioCap n)^2 * (2^block n m * threshold n m) ∧
    2^m ≤ ratioCap n * threshold n m := by
  let V := ratioCap n
  have hv : 0<V := by dsimp [V,ratioCap]; positivity
  have h₂ : 2^m ≤ V * threshold n m := (ceilDiv_le_iff_le_mul hv).1 (le_max_right ..)
  have h₁ : (2^m)^2 ≤ (V^2 * 2^block n m) * threshold n m :=
    (ceilDiv_le_iff_le_mul (by positivity)).1 (le_max_left ..)
  refine ⟨?_,by simpa only [mul_assoc] using h₁,h₂⟩
  by_contra! h
  rw [show threshold n m = 0 by omega, mul_zero] at h₂
  exact (Nat.not_le_of_lt (by positivity)) h₂

theorem within_excess (n m F : ℕ)
    (first : (2^m)^2 ≤ 64^2 * (2*n+1)^2 * 2^n * F)
    (second : (2^m)^2 * (2^budgetBits n)^2 ≤ 64^2 * (2*n+1)^4 * 2^n * F^2) :
    threshold n m ≤ F := by
  let S := 2^budgetBits n
  let D := 2^((n+1)/2-budgetBits n)
  let C := 2*n+1
  let V := ratioCap n
  have vdef : V=64*C^2*D := rfl
  have hSD : 2^n ≤ (S*D)^2 := by
    dsimp [S,D]
    rw [←pow_add,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold budgetBits
    omega
  have hv : 0<V := by rw [vdef]; dsimp [C,D]; positivity
  have hs : 0<S := by dsimp [S]; positivity
  have cpos : 1 ≤ C := by dsimp [C]; omega
  have r₂ : 2^m ≤ V * F := by
    have h : ((2^m)*S)^2 ≤ ((V*F)*S)^2 := calc
      _ = (2^m)^2 * S^2 := mul_pow .. 
      _ ≤ 64^2 * C^4 * 2^n * F^2 := second
      _ ≤ 64^2 * C^4 * (S*D)^2 * F^2 := by gcongr
      _ = _ := by rw [vdef]; ring
    exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp h) hs
  apply max_le
  · apply (ceilDiv_le_iff_le_mul (show 0<V^2*2^block n m by positivity)).2
    by_cases hsmall : m ≤ 2*budgetBits n
    · rw [block,min_eq_left hsmall]
      calc
        _ = (2^m)*(2^m) := sq _
        _ ≤ (2^m) * (V*F) := Nat.mul_le_mul_left _ r₂
        _ ≤ (2^m) * (V^2*F) := by gcongr; nlinarith only [Nat.mul_le_mul_left V hv]
        _ = _ := by ring
    · rw [block,min_eq_right (by omega),Nat.mul_comm 2 (budgetBits n),pow_mul]
      calc
        _ ≤ 64^2*C^2*2^n*F := first
        _ ≤ 64^2*C^4*(S*D)^2*F :=
          Nat.mul_le_mul_right F (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<C) (by decide : 2≤4))) hSD)
        _ = _ := by change _ = V^2*S^2*F; rw [vdef]; ring
  · exact (ceilDiv_le_iff_le_mul hv).2 r₂

end PESS.IntegerHeadlineThreshold
