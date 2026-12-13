import Mathlib.Data.Nat.Choose.Basic

/-!
Numerical inequalities for the two ternary product laws used in Appendix F.
This module checks the finite multinomial formulas after clearing denominators.
The entropy comparisons are checked separately by rational enclosures.
-/
namespace PESS.ColumnRates
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Unnormalised weight of sum d ≥ 0 in n draws, with sign weights
a, a and zero weight b. If there are j minus signs there must be j+d
plus signs. Negative sums have the same weight by sign symmetry. -/
def coeff (a b n d : Nat) : Nat :=
  ((List.range ((n-d)/2 + 1)).map fun j =>
    n.choose j * (n-j).choose (j+d) * a^(2*j+d) * b^(n-2*j-d)).sum

/-- With nonzero probability z = .059717, zero column sums occur
with probability below .468 before imposing the row caps. -/
theorem zero_column :
    1000 * coeff 59717 1880566 16 0 < 468 * 2000000^16 := by
  decide +kernel

/-- For p = .073, write t(n,d) for the unnormalised coefficient.
Conditioning on a nonzero first entry in the weighted mixture gives
73 * (t(15,1)/t(16,0) + (t(15,0)+t(15,2))/(2*t(16,1))).
The common positive denominator is 2*t(16,0)*t(16,1). -/
def numerator : Nat :=
  73 * (2 * coeff 73 1854 15 1 * coeff 73 1854 16 1 +
    (coeff 73 1854 15 0 + coeff 73 1854 15 2) * coeff 73 1854 16 0)

def denominator : Nat := 2 * coeff 73 1854 16 0 * coeff 73 1854 16 1

theorem row_cap :
    0 < denominator ∧ 59716035 * denominator < 1000000000 * numerator ∧
    1000000000 * numerator < 59716036 * denominator ∧
    1000000 * numerator < 59717 * denominator := by
  decide +kernel

#print axioms zero_column
#print axioms row_cap
end PESS.ColumnRates
