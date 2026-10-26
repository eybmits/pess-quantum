module

public import Mathlib.Tactic

@[expose] public section

/-!
# Integer-valued representation profiles

Exact counting and squared-discrepancy identities used by the excess sampler.
These are finite mathematical statements. They do not assert that a quantum
circuit prepares the associated probability law, or bound such a circuit's cost.
-/

namespace PESS.ExcessProfile

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def population (f : ι → ℕ) : ℕ := ∑ i, f i
def excess (f : ι → ℕ) : ℕ := ∑ i, (f i - 1)
def holes (f : ι → ℕ) : ℕ := ∑ i, if f i = 0 then 1 else 0
def orderedPairs (f : ι → ℕ) : ℕ := ∑ i, f i * (f i - 1)
def positiveEnergy (f : ι → ℕ) : ℕ := ∑ i, (f i - 1)^2
noncomputable def energy (f : ι → ℕ) : ℝ := ∑ i, ((f i : ℝ) - 1)^2

theorem population_add_holes (f : ι → ℕ) :
    population f + holes f = excess f + Fintype.card ι := by
  calc
    population f + holes f = ∑ i, (f i + if f i = 0 then 1 else 0) := by
      simp only [population, holes, Finset.sum_add_distrib]
    _ = ∑ i, ((f i - 1) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      cases f i <;> simp
    _ = excess f + Fintype.card ι := by
      simp [excess, Finset.sum_add_distrib]

theorem orderedPairs_eq_positiveEnergy_add_excess (f : ι → ℕ) :
    orderedPairs f = positiveEnergy f + excess f := by
  unfold orderedPairs positiveEnergy excess
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases f i with
  | zero => simp
  | succ n => simp; ring

theorem excess_le_positiveEnergy (f : ι → ℕ) :
    excess f ≤ positiveEnergy f := by
  apply Finset.sum_le_sum
  intro i _
  have h : ∀ k : ℕ, k ≤ k^2 := by
    intro k
    cases k with
    | zero => simp
    | succ k => nlinarith
  exact h (f i - 1)

theorem twice_excess_le_orderedPairs (f : ι → ℕ) :
    2 * excess f ≤ orderedPairs f := by
  rw [orderedPairs_eq_positiveEnergy_add_excess]
  have := excess_le_positiveEnergy f
  omega

theorem holes_le_excess (f : ι → ℕ)
    (hpopulation : Fintype.card ι ≤ population f) :
    holes f ≤ excess f := by
  have := population_add_holes f
  omega

theorem energy_eq_positiveEnergy_add_holes (f : ι → ℕ) :
    energy f = (positiveEnergy f : ℝ) + (holes f : ℝ) := by
  unfold energy positiveEnergy holes
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases f i with
  | zero => norm_num
  | succ n => simp

theorem energy_eq_pairs_sub_surplus (f : ι → ℕ) :
    energy f = (orderedPairs f : ℝ) - ((population f : ℝ) - Fintype.card ι) := by
  have hmass := population_add_holes f
  have hpairs := orderedPairs_eq_positiveEnergy_add_excess f
  have hmassR : (population f : ℝ) + holes f = excess f + Fintype.card ι := by
    exact_mod_cast hmass
  have hpairsR : (orderedPairs f : ℝ) = positiveEnergy f + excess f := by
    exact_mod_cast hpairs
  rw [energy_eq_positiveEnergy_add_holes]
  linarith

theorem energy_pos (f : ι → ℕ) (hexcess : 0 < excess f) : 0 < energy f := by
  rw [energy_eq_positiveEnergy_add_holes]
  have hpos : (0 : ℝ) < positiveEnergy f := by
    exact_mod_cast lt_of_lt_of_le hexcess (excess_le_positiveEnergy f)
  positivity

theorem energy_le_twice_positiveEnergy (f : ι → ℕ)
    (hpopulation : Fintype.card ι ≤ population f) :
    energy f ≤ 2 * (positiveEnergy f : ℝ) := by
  rw [energy_eq_positiveEnergy_add_holes]
  have h : holes f ≤ positiveEnergy f :=
    le_trans (holes_le_excess f hpopulation) (excess_le_positiveEnergy f)
  have hR : (holes f : ℝ) ≤ positiveEnergy f := by exact_mod_cast h
  linarith

theorem collision_numerator_eq (f : ι → ℕ) :
    (∑ i, if 2 ≤ f i then ((f i : ℝ) - 1)^2 else 0) =
      (positiveEnergy f : ℝ) := by
  unfold positiveEnergy
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases f i with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n =>
      have h : 2 ≤ n + 1 + 1 := by omega
      simp [h]

/-- At least half of the ideal squared-discrepancy probability lies on collisions. -/
theorem collision_probability_at_least_half (f : ι → ℕ)
    (hpopulation : Fintype.card ι ≤ population f) (hexcess : 0 < excess f) :
    (1 : ℝ) / 2 ≤
      (∑ i, if 2 ≤ f i then ((f i : ℝ) - 1)^2 else 0) / energy f := by
  rw [collision_numerator_eq]
  apply (le_div_iff₀ (energy_pos f hexcess)).2
  have h := energy_le_twice_positiveEnergy f hpopulation
  linarith

end PESS.ExcessProfile
