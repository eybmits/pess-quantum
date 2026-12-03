import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The final second-moment step in the random-input argument. Statements
apply to a finite sample space with any probability mass function. -/
namespace PESSMoments
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]

noncomputable def hit (p : Ω → ℝ) (y : Ω → ℕ) : ℝ :=
  ∑ i, if y i = 0 then 0 else p i

theorem second_moment (p : Ω → ℝ) (y : Ω → ℕ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (y i : ℝ))^2 ≤ hit p y * ∑ i, p i * (y i : ℝ)^2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split <;> simp [hp]
  · intro i _
    positivity [hp i]
  · intro i _
    split
    · next h => simp [h]
    · ring_nf
      exact le_rfl

/-- A finite bound with the diagonal and off-diagonal error already
combined in δ. A proof of the moment hypotheses for the filtered random
subset sums is still required to apply it to the manuscript. -/
theorem random_hit_bound (p : Ω → ℝ) (y : Ω → ℕ) (hp : ∀ i, 0 ≤ p i)
    (mu eps delta : ℝ) (hm : 0 < mu) (he1 : eps ≤ 1) (hd : 0 ≤ delta)
    (first : (1-eps)*mu ≤ ∑ i, p i * (y i : ℝ))
    (second : (∑ i, p i * (y i : ℝ)^2) ≤ (1+delta)*mu^2) :
    (1-eps)^2/(1+delta) ≤ hit p y := by
  have hn : 0 ≤ hit p y := by
    unfold hit
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hp]
  have lower : 0 ≤ (1-eps)*mu := mul_nonneg (by linarith) hm.le
  have sq := pow_le_pow_left₀ lower first 2
  have hh := (second_moment p y hp).trans (mul_le_mul_of_nonneg_left second hn)
  have full : (1-eps)^2*mu^2 ≤ (hit p y*(1+delta))*mu^2 := by
    calc
      _ = ((1-eps)*mu)^2 := by ring
      _ ≤ _ := sq.trans hh
      _ = _ := by ring
  exact (div_le_iff₀ (by linarith)).2 ((le_of_mul_le_mul_right full (sq_pos_of_pos hm)))

end PESSMoments
