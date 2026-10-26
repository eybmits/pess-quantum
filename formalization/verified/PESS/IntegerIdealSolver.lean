module

public import PESS.QuantumUniformSolver
public import Mathlib.Tactic

@[expose] public section

/-!
# Positive integer boxes: complete ideal functional correctness

The uniform ideal solver is instantiated on genuine bounded digits and
modulus `W+1`. No total wraps around this modulus, so every returned pair
has literally equal integer totals. This is an end-to-end *functional*
theorem for the exact ideal solver, not the manuscript's efficient
coherent-table implementation or its quarter-exponent resource theorem.
-/

open scoped BigOperators

namespace PESS.IntegerIdealSolver

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Box (d : ι → ℕ) := ∀ i, Fin (d i)

def value (a : ι → ℕ) {d : ι → ℕ} (x : Box d) : ℕ :=
  ∑ i, a i * (x i).val

def span (d a : ι → ℕ) : ℕ := ∑ i, (d i - 1) * a i

omit [DecidableEq ι] in
theorem value_le_span (d a : ι → ℕ) (x : Box d) : value a x ≤ span d a := by
  apply Finset.sum_le_sum
  intro i hi
  have h := (x i).isLt
  have hb : (x i).val ≤ d i - 1 := by omega
  simpa [mul_comm] using Nat.mul_le_mul_left (a i) hb

def residue (d a : ι → ℕ) (x : Box d) : ZMod (span d a + 1) := value a x

omit [DecidableEq ι] in
theorem residue_eq_iff (d a : ι → ℕ) (x y : Box d) :
    residue d a x = residue d a y ↔ value a x = value a y := by
  constructor
  · intro h
    have hx : value a x < span d a + 1 := by have := value_le_span d a x; omega
    have hy : value a y < span d a + 1 := by have := value_le_span d a y; omega
    have hv := congrArg ZMod.val h
    simpa [residue, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hv
  · intro h
    simp [residue, h]

noncomputable def solverLaw (d a : ι → ℕ) [Nonempty (Box d)] :
    DenseBin.Law (Option (Box d × Box d)) :=
  QuantumUniformSolver.solverLaw (residue d a)

/-- The exact ideal PESS algorithm has no false positives and success at least 2/3. -/
theorem integer_ideal_solver_correct (d a : ι → ℕ) [Nonempty (Box d)]
    (hpigeon : span d a < (∏ i, d i) - 1) :
    (∀ xy, ¬ (xy.1 ≠ xy.2 ∧ value a xy.1 = value a xy.2) →
      (solverLaw d a).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ ∑ xy, (solverLaw d a).weight (some xy) := by
  have hq : span d a + 1 < Fintype.card (Box d) := by
    simp only [Box, Fintype.card_pi, Fintype.card_fin]
    omega
  obtain ⟨hsupport, hsuccess⟩ := QuantumUniformSolver.uniform_ideal_solver_correct
    (residue d a) hq
  constructor
  · intro xy hxy
    apply hsupport
    simpa only [QuantumUniformSolver.validPair, residue_eq_iff] using hxy
  · exact hsuccess

end PESS.IntegerIdealSolver
