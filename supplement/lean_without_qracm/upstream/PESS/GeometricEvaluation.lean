module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

@[expose] public section

/-!
# Repeated doubling for geometric sums

`evaluate` is the actual halving recursion. It computes both the power and
the geometric sum, using logarithmically many ring operations and no division
by `1-z`. The operation bound is arithmetic, not a finite-precision circuit
cost bound.
-/

open scoped BigOperators

namespace PESS.GeometricEvaluation

variable {R : Type*} [CommSemiring R]

def combine (x y : R × R) : R × R := (x.1 * y.1, x.2 + x.1 * y.2)

def specification (z : R) (n : ℕ) : R × R :=
  (z ^ n, ∑ j ∈ Finset.range n, z ^ j)

theorem combine_specification (z : R) (n m : ℕ) :
    combine (specification z n) (specification z m) = specification z (n + m) := by
  apply Prod.ext
  · simp [combine, specification, pow_add]
  · simp only [combine, specification, Finset.sum_range_add, pow_add]
    rw [Finset.mul_sum]

def evaluate (z : R) (n : ℕ) : R × R :=
  if hn : n = 0 then (1, 0)
  else
    let half := evaluate z (n / 2)
    let doubled := combine half half
    if n % 2 = 0 then doubled else combine doubled (z, 1)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

/-- The computed pair equals the full power-and-geometric-sum specification. -/
theorem evaluate_correct (z : R) (n : ℕ) : evaluate z n = specification z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [evaluate]
    split_ifs with hn heven
    · subst n
      simp [specification]
    · rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      dsimp only
      rw [combine_specification]
      have h : n / 2 + n / 2 = n := by omega
      rw [h]
    · rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      dsimp only
      rw [combine_specification]
      have hsingle : (z, (1 : R)) = specification z 1 := by simp [specification]
      rw [hsingle, combine_specification]
      have h : n / 2 + n / 2 + 1 = n := by omega
      rw [h]

def rounds (n : ℕ) : ℕ :=
  if hn : n = 0 then 0 else rounds (n / 2) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

theorem rounds_eq_log2_add_one {n : ℕ} (hn : 0 < n) :
    rounds n = n.log2 + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [rounds, dite_eq_right (by omega)]
    by_cases hn2 : 2 ≤ n
    · have hhalf : 0 < n / 2 := Nat.div_pos hn2 (by decide)
      rw [ih (n / 2) (Nat.div_lt_self hn (by decide)) hhalf,
        Nat.log2_def n, ite_eq_left hn2]
    · have hn1 : n = 1 := by omega
      subst n
      norm_num [rounds, Nat.log2_def]

/-- Charge each call to `combine` by its two multiplications and one addition. -/
def arithmeticOps (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else arithmeticOps (n / 2) + 3 + if n % 2 = 0 then 0 else 3
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

theorem arithmeticOps_le_rounds (n : ℕ) : arithmeticOps n ≤ 6 * rounds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [arithmeticOps, rounds]
    split_ifs with hn heven
    · simp
    · have h := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega
    · have h := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega

theorem arithmeticOps_logarithmic (n : ℕ) :
    arithmeticOps n ≤ 6 * (n.log2 + 1) := by
  by_cases hn : n = 0
  · subst n
    norm_num [arithmeticOps]
  · simpa [rounds_eq_log2_add_one (Nat.pos_of_ne_zero hn)] using arithmeticOps_le_rounds n

end PESS.GeometricEvaluation
