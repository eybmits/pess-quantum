module

public import PESS.SearchExecution

@[expose] public section

/-!
# An executable multiplicity-sensitive search cap

The mark lower bound is given as the rational number numerator/denominator.
The cap uses only natural arithmetic and integer square root, and is total
even for wrong guesses or a zero numerator. Validity of output does not
require the lower bound. Under the promise its success is at least 1/4 and
its cap is at most eight times the square root of the domain/mark ratio.
-/

namespace PESS.SearchBudget

open scoped BigOperators
open SearchExecution QuantumExcessExecution

/-- No real ceiling, approximate comparison, or promise-dependent branch. -/
def rationalCap (B numerator denominator : ℕ) : ℕ :=
  2 ^ Nat.log2 (4 * (Nat.sqrt (B * denominator / numerator) + 1))

theorem rationalCap_power_two (B numerator denominator : ℕ) :
    ∃ bits, rationalCap B numerator denominator = 2 ^ bits := ⟨_, rfl⟩

theorem rationalCap_rounding (B numerator denominator : ℕ) :
    rationalCap B numerator denominator ≤ 4 * (Nat.sqrt (B * denominator / numerator) + 1) ∧
      4 * (Nat.sqrt (B * denominator / numerator) + 1) < 2 * rationalCap B numerator denominator := by
  constructor
  · exact Nat.log2_self_le (by positivity)
  · have h := Nat.lt_log2_self (n := 4 * (Nat.sqrt (B * denominator / numerator) + 1))
    simpa only [rationalCap, pow_succ, mul_comm] using h

theorem rationalCap_pos (B numerator denominator : ℕ) :
    0 < rationalCap B numerator denominator := by unfold rationalCap; positivity

theorem quotient_bounds (A n : ℕ) (hn : 0 < n) :
    (A / n : ℕ) ≤ (A : ℝ) / n ∧ (A : ℝ) / n < (A / n : ℕ) + 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnr).2
    exact_mod_cast Nat.div_mul_le_self A n
  · apply (div_lt_iff₀ hnr).2
    have hm := Nat.mod_lt A hn
    have hd := Nat.mod_add_div A n
    have h : A < (A / n + 1) * n := by nlinarith
    exact_mod_cast h

theorem root_quotient_bounds (B numerator denominator : ℕ) (hn : 0 < numerator) :
    (Nat.sqrt (B * denominator / numerator) : ℝ) ≤ Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) ∧
    Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) ≤
      (Nat.sqrt (B * denominator / numerator) : ℝ) + 1 := by
  let D := B * denominator / numerator
  have hrat : (0 : ℝ) ≤ (B * denominator : ℕ) / (numerator : ℝ) := by positivity
  have hq := quotient_bounds (B * denominator) numerator hn
  constructor
  · exact (nat_sqrt_bounds D).1.trans (Real.sqrt_le_sqrt hq.1)
  · have hn := Nat.lt_succ_sqrt' D
    have hs : ((D : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Nat.succ_le_iff.mpr hn)
    have hr := Real.sq_sqrt hrat
    have hp := Real.sqrt_nonneg ((B * denominator : ℕ) / (numerator : ℝ))
    change Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) ≤ (Nat.sqrt D : ℝ) + 1
    have hd := hq.2
    change (B * denominator : ℕ) / (numerator : ℝ) < (D : ℝ) + 1 at hd
    nlinarith [show (0 : ℝ) ≤ Nat.sqrt D by positivity]

/-- The cap remains controlled even when a guessed mark lower bound is too large. -/
theorem rationalCap_upper (B numerator denominator : ℕ) (hn : 0 < numerator) :
    (rationalCap B numerator denominator : ℝ) ≤
      4 * Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) + 4 := by
  have hs := (root_quotient_bounds B numerator denominator hn).1
  simp only [Nat.cast_mul] at hs
  have hcap : (rationalCap B numerator denominator : ℝ) ≤
      4 * ((Nat.sqrt (B * denominator / numerator) : ℝ) + 1) := by
    exact_mod_cast (rationalCap_rounding B numerator denominator).1
  simp only [Nat.cast_mul]
  linarith

theorem rationalCap_bounds (B numerator denominator : ℕ) (hn : 0 < numerator)
    (hlarge : numerator ≤ B * denominator) :
    2 * Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) ≤ rationalCap B numerator denominator ∧
    (rationalCap B numerator denominator : ℝ) ≤
      8 * Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) := by
  have hs := root_quotient_bounds B numerator denominator hn
  have hone : (1 : ℝ) ≤ (B * denominator : ℕ) / (numerator : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < numerator)).2
    simpa only [one_mul] using (show (numerator : ℝ) ≤ (B * denominator : ℕ) by exact_mod_cast hlarge)
  have hroot : (1 : ℝ) ≤ Real.sqrt ((B * denominator : ℕ) / (numerator : ℝ)) := by
    simpa using Real.sqrt_le_sqrt hone
  simp only [Nat.cast_mul] at hs hroot
  have hround := rationalCap_rounding B numerator denominator
  have hlo : 4 * ((Nat.sqrt (B * denominator / numerator) : ℝ) + 1) <
      2 * (rationalCap B numerator denominator : ℝ) := by exact_mod_cast hround.2
  have hhi : (rationalCap B numerator denominator : ℝ) ≤
      4 * ((Nat.sqrt (B * denominator / numerator) : ℝ) + 1) := by exact_mod_cast hround.1
  simp only [Nat.cast_mul]
  constructor <;> linarith

variable {X : Type*} [Fintype X] [Nonempty X]

theorem rationalCap_valid (B numerator denominator : ℕ)
    (hB : Fintype.card X ≤ B) (hn : 0 < numerator) (hd : 0 < denominator)
    (hlarge : numerator ≤ B * denominator) :
    1 ≤ (rationalCap B numerator denominator : ℝ) *
      Real.sqrt (3 * (((numerator : ℝ) / denominator) / (4 * searchDimension X))) := by
  let t : ℝ := (B * denominator : ℕ) / (numerator : ℝ)
  let p : ℝ := 3 * (((numerator : ℝ) / denominator) / (4 * searchDimension X))
  have hnr : (0 : ℝ) < numerator := by exact_mod_cast hn
  have hdr : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hR : (0 : ℝ) < searchDimension X := by
    exact_mod_cast QuantumPaddedExecution.sourceDimension_pos (Fintype.card X)
  have hRB : (searchDimension X : ℝ) ≤ 2 * B := by
    have h := searchDimension_bounds (X := X)
    exact_mod_cast h.2.le.trans (Nat.mul_le_mul_left 2 hB)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have htp : t * p = 3 * B / (4 * searchDimension X) := by
    dsimp [t, p]
    push_cast
    field_simp
  have hprod : (3 : ℝ) / 8 ≤ t * p := by
    rw [htp]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * searchDimension X)).2
    linarith
  have hsquare : (Real.sqrt t * Real.sqrt p) ^ 2 = t * p := by
    rw [mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hp]
  have hmul : (1 : ℝ) / 2 ≤ Real.sqrt t * Real.sqrt p := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg p)]
  have hcap := (rationalCap_bounds B numerator denominator hn hlarge).1
  have hm := mul_le_mul_of_nonneg_right hcap (Real.sqrt_nonneg p)
  change 1 ≤ (rationalCap B numerator denominator : ℝ) * Real.sqrt p
  change 2 * Real.sqrt t * Real.sqrt p ≤ _ at hm
  nlinarith

/-- Concrete successful search with an executable integer/rational cap. -/
theorem rational_search_success (p : X → Bool) (B numerator denominator : ℕ)
    (hB : Fintype.card X ≤ B) (hn : 0 < numerator) (hd : 0 < denominator)
    (hlarge : numerator ≤ B * denominator)
    (hmarked : (numerator : ℝ) / denominator ≤ markedCount p) :
    (1 : ℝ) / 4 ≤ ∑ x, cappedOutputWeight p (rationalCap B numerator denominator) x := by
  apply capped_search_success p _ ((numerator : ℝ) / denominator)
    (by positivity) hmarked
  exact rationalCap_valid B numerator denominator hB hn hd hlarge

end PESS.SearchBudget
