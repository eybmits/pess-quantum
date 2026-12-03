import Analysis.IntegerHeadlineBudget
import Mathlib.Data.Nat.Choose.Bounds

/-! Produce every candidate radius in one multiplicative scan of a binomial
row. Both time and the integer widths of its intermediates are polynomial. -/
namespace PESS.IntegerRadiusWork
open IntegerHeadlineBudget

structure Row where
  coefficient : ℕ
  first : Option ℕ
  cost : ℕ

def scan (h threshold factor : ℕ) : ℕ → Row
  | 0 => ⟨1,if threshold≤factor then some 0 else none,3⟩
  | j+1 =>
    let prev := scan h threshold factor j
    let c := prev.coefficient*(h-j)/(j+1)
    ⟨c,prev.first.orElse (fun _ => if threshold≤factor*c then some (j+1) else none),prev.cost+9⟩

theorem coefficient_value (h threshold factor d : ℕ) :
    (scan h threshold factor d).coefficient=h.choose d := by
  induction d with
  | zero => simp [scan]
  | succ d ih =>
    simp only [scan,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos d)]

theorem coefficient_width (h threshold factor d : ℕ) :
    (scan h threshold factor d).coefficient*(h-d) ≤ 2^h*h :=
  Nat.mul_le_mul ((coefficient_value ..).le.trans (Nat.choose_le_two_pow ..)) (Nat.sub_le ..)

theorem scan_cost (h threshold factor d : ℕ) : (scan h threshold factor d).cost=9*d+3 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [scan,ih]; omega

private theorem first_value (h d : ℕ) :
    (scan h (2^scale h) ((h+1)^2) d).first =
      if radius h≤d then some (radius h) else none := by
  have bound := (radius_bounds h).2.1
  have before (j : ℕ) (hj : j<radius h) : ¬2^scale h≤(h+1)^2*h.choose j := by
    let ex : ∃ v, 2^scale h≤(h+1)^2*h.choose v := ⟨radius h,bound⟩
    have hh : j<Nat.find ex := hj
    exact Nat.find_min ex hh
  induction d with
  | zero =>
    by_cases iz : radius h=0
    · rw [iz,Nat.choose_zero_right,mul_one] at bound
      simp [scan,iz,bound]
    · have hh := before 0 (by omega)
      simp [scan,iz,show ¬2^scale h≤(h+1)^2 by simpa using hh]
  | succ d ih =>
    have val : (scan h (2^scale h) ((h+1)^2) (d+1)).coefficient=h.choose (d+1) := coefficient_value ..
    change (scan h (2^scale h) ((h+1)^2) d).first.orElse (fun _ =>
      if 2^scale h ≤ (h+1)^2*(scan h (2^scale h) ((h+1)^2) (d+1)).coefficient
      then some (d+1) else none) = _
    rw [ih,val]
    by_cases early : radius h≤d
    · simp [early,early.trans (Nat.le_succ d)]
    · by_cases atD : radius h=d+1
      · rw [atD] at bound ⊢
        simp [bound]
      · have hh := before (d+1) (by omega)
        simp [early,hh,show ¬radius h≤d+1 by omega]

/-- Building the dyadic threshold by doubling takes at most h additional
word operations. The fixed scale and integer factor use a constant allowance. -/
def run (h : ℕ) : ℕ × ℕ :=
  let z := scan h (2^scale h) ((h+1)^2) h
  (z.first.getD 0,z.cost+h+6)

theorem run_value (h : ℕ) : (run h).1=radius h := by
  have m := (radius_bounds h).1
  simp [run,first_value,show radius h≤h by omega]

theorem run_cost (h : ℕ) : (run h).2=10*h+9 := by simp [run,scan_cost]; omega

end PESS.IntegerRadiusWork
