module

public import PESS.RationalComplex
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! A rational square-root bracket after a prescribed number of bisections. -/

namespace PESS.NumericSquareRoot

def bracket (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | p + 1 =>
    let z := bracket x p
    let mid := (z.1 + z.2) / 2
    if mid ^ 2 ≤ x then (mid, z.2) else (z.1, mid)

theorem bracket_invariant (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (p : ℕ) :
    0 ≤ (bracket x p).1 ∧ (bracket x p).1 ≤ (bracket x p).2 ∧
    (bracket x p).2 ≤ 1 ∧ (bracket x p).1 ^ 2 ≤ x ∧
    x ≤ (bracket x p).2 ^ 2 ∧ (bracket x p).2 - (bracket x p).1 = (1 / 2 : ℚ) ^ p := by
  induction p with
  | zero => simpa [bracket] using And.intro hx0 hx1
  | succ p ih =>
    rcases ih with ⟨hlo, horder, hhi, hlosq, hhisq, hwidth⟩
    rw [bracket]
    split_ifs with hmid
    · refine ⟨by linarith, by linarith, hhi, hmid, hhisq, ?_⟩
      rw [pow_succ]
      linarith
    · refine ⟨hlo, by linarith, by linarith, hlosq, (lt_of_not_ge hmid).le, ?_⟩
      rw [pow_succ]
      linarith

def upper (p : ℕ) (x : ℚ) : ℚ := (bracket x p).2

theorem upper_error (p : ℕ) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (x : ℝ) ≤ (upper p x : ℝ) ∧
      (upper p x : ℝ) - Real.sqrt (x : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
  obtain ⟨hlo, horder, hhi, hlosq, hhisq, hwidth⟩ := bracket_invariant x hx0 hx1 p
  have hloR : (0 : ℝ) ≤ (bracket x p).1 := by exact_mod_cast hlo
  have horderR : ((bracket x p).1 : ℝ) ≤ (bracket x p).2 := by exact_mod_cast horder
  have hlosqR : ((bracket x p).1 : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast hlosq
  have hhisqR : (x : ℝ) ≤ ((bracket x p).2 : ℝ) ^ 2 := by exact_mod_cast hhisq
  have hwidthR : ((bracket x p).2 : ℝ) - ((bracket x p).1 : ℝ) = (1 / 2 : ℝ) ^ p := by
    have hc := congrArg (fun r : ℚ => (r : ℝ)) hwidth
    push_cast at hc
    exact hc
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hs := Real.sq_sqrt hx0R
  have hs0 := Real.sqrt_nonneg (x : ℝ)
  have hlower : ((bracket x p).1 : ℝ) ≤ Real.sqrt (x : ℝ) := by nlinarith
  have hupper : Real.sqrt (x : ℝ) ≤ ((bracket x p).2 : ℝ) := by nlinarith
  exact ⟨hupper, by dsimp [upper]; linarith⟩

theorem upper_range (p : ℕ) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ upper p x ∧ upper p x ≤ 1 := by
  obtain ⟨hlo, horder, hhi, _⟩ := bracket_invariant x hx0 hx1 p
  exact ⟨hlo.trans horder, hhi⟩

end PESS.NumericSquareRoot
