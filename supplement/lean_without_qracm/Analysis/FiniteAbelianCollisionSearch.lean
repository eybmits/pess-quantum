import Analysis.FiniteAbelianCollisionPrefix
import PESS.AlgorithmComposition

/-! Two genuine search measurements after the measured target.
Failures are retained, and the second predicate excludes the first
answer. A single correct scale needs only a constant number of retries. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open DenseBin DenseAlgorithmLaw SearchExecution ProbabilisticControl AlgorithmComposition QuantumUniformSolver

section Search
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] (f : X → Y) (r : Y)

def twoSearch : Law (Option (X × X)) where
  weight o := match o with
    | none => 1 - ∑ x, ∑ y, pairWeight f r x y
    | some xy => pairWeight f r xy.1 xy.2
  weight_nonneg o := by
    cases o with
    | none => exact sub_nonneg.mpr (pairWeight_sum_le_one f r)
    | some xy => exact pairWeight_nonneg f r _ _
  weight_sum := by rw [Fintype.sum_option,Fintype.sum_prod_type]; ring

def valid (f : X → Y) (z : X × X) : Prop := z.1 ≠ z.2 ∧ f z.1 = f z.2

omit [Fintype Y] in
theorem twoSearch_valid (z : X × X) (h : ¬valid f z) :
    (twoSearch f r).weight (some z) = 0 := by
  by_contra hn
  obtain ⟨hx,hy,ne⟩ := pairWeight_valid f r z.1 z.2 hn
  exact h ⟨ne,hx.trans hy.symm⟩

omit [Fintype Y] in
theorem twoSearch_success (h : 2 ≤ multiplicity f r) :
    (1:ℝ)/16 ≤ success (twoSearch f r) := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
  rw [success,Fintype.sum_prod_type]
  simp only [Finset.mem_filter] at hx hy
  exact pairWeight_success f r ⟨x,y,ne,hx.2,hy.2⟩

variable (p : Law Y)

def onePass := bindLaw p (twoSearch f)

theorem onePass_valid (z : X × X) (h : ¬valid f z) :
    (onePass f p).weight (some z) = 0 :=
  Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ (twoSearch_valid f y z h)

theorem onePass_success (h : (1:ℝ)/10 ≤ ∑ y, if 2 ≤ multiplicity f y then p.weight y else 0) :
    (1:ℝ)/160 ≤ success (onePass f p) := by
  rw [onePass,bind_success,Law.expect]
  apply le_trans (b:=(∑ y, if 2 ≤ multiplicity f y then p.weight y else 0) * (1/16))
  · linarith
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  split
  · exact mul_le_mul_of_nonneg_left (twoSearch_success f y ‹_›) (p.weight_nonneg y)
  · rw [zero_mul]
    exact mul_nonneg (p.weight_nonneg y) (success_nonneg _)

theorem repeated_success (h : (1:ℝ)/10 ≤ ∑ y, if 2 ≤ multiplicity f y then p.weight y else 0) :
    (2:ℝ)/3 ≤ success (retryLaw (onePass f p) 320) := by
  apply retry_two_thirds
  have H := onePass_success f p h
  rw [success,attempt_sum_some] at H
  norm_num
  linarith

end Search

end
end PESS.FiniteAbelianCollision
