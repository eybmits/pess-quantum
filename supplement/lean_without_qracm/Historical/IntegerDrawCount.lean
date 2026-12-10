import Historical.IntegerDenseRun
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Compute the sample count from the visible key, with an integer square
root by descending binary digits. All midpoint squares and comparisons are
ordinary arithmetic; the true collision count is absent from this code. -/
namespace PESS.IntegerDrawCount
open IntegerDenseRun IntegerHeadlineThreshold ConcreteDense IntegerHeadlineBudget Polynomial

def refineRoot (x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo,1)
  | j+1, lo =>
    let mid := lo+2^j
    let next :=  refineRoot x j (if mid*mid≤x then mid else lo)
    (next.1,next.2+6)

theorem search (x j lo : ℕ) (lower : lo^2≤x) (upper : x<(lo+2^j)^2) :
    (refineRoot x j lo).1=x.sqrt ∧ (refineRoot x j lo).2=6*j+1 := by
  induction j generalizing lo with
  | zero =>
    simp only [pow_zero] at upper
    exact ⟨le_antisymm (Nat.le_sqrt'.2 lower) (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 upper)),rfl⟩
  | succ j ih =>
    simp only [refineRoot]
    split
    next good =>
      obtain ⟨h,c⟩ := ih (lo+2^j) (by simpa only [pow_two] using good)
        (by simpa only [pow_succ,Nat.mul_two,Nat.add_assoc] using upper)
      exact ⟨h,by omega⟩
    next bad =>
      obtain ⟨h,c⟩ := ih lo lower (by simpa only [pow_two] using lt_of_not_ge bad)
      exact ⟨h,by omega⟩

private theorem delta_le (n m : ℕ) : threshold n m≤(2^m)^2 := by
  let M := (2:ℕ)^m
  let V := ratioCap n
  have hv : 0<V := by dsimp [V,ratioCap]; positivity
  unfold threshold
  apply max_le
  · apply (ceilDiv_le_iff_le_mul (by positivity)).2
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · apply (ceilDiv_le_iff_le_mul hv).2
    apply le_trans _ (Nat.le_mul_of_pos_left _ hv)
    simpa only [pow_two] using Nat.le_mul_of_pos_left (2^m) (by positivity : 0 < (2:ℕ)^m)

def argument (n m : ℕ) := min (2^(block n m)*threshold n m) ((threshold n m)^2)

theorem argument_size (n m : ℕ) : (argument n m).size≤4*m+1 := by
  have h := (min_le_right (2^(block n m)*threshold n m) ((threshold n m)^2)).trans
    (Nat.pow_le_pow_left (delta_le n m) 2)
  have base : (((2:ℕ)^m)^2)^2=2^(4*m) := by rw [←pow_mul,←pow_mul]; ring_nf
  rw [base] at h
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

def counted (n : ℕ) (ws : List ℕ) : ℕ × ℕ :=
  let m := ws.length
  let h := block n m
  let x := argument n m
  let root := refineRoot x x.size 0
  let numerator := 20*(addressLoss m ws.sum.size (radiusCap h)*2^m)*(2*(m+1))
  (numerator/root.1+1,root.2+12*(n+m+1)+64)

theorem counted_spec (n : ℕ) (ws : List ℕ) :
    (counted n ws).1=draws n ws ∧ (counted n ws).2 ≤ 6*(4*ws.length+1)+1+12*(n+ws.length+1)+64 := by
  let x := argument n ws.length
  have h := Nat.lt_size_self x
  have up : x<(0+2^x.size)^2 := by
    rw [Nat.zero_add,pow_two]; exact h.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨v,c⟩ := search x x.size 0 (by simp) up
  refine ⟨?_,?_⟩
  · change _/(refineRoot x x.size 0).1+1=_; rw [v]; rfl
  · change (refineRoot x x.size 0).2+12*(n+ws.length+1)+64≤_; rw [c]
    have hx : x.size≤4*ws.length+1 := argument_size ..
    omega

end PESS.IntegerDrawCount
