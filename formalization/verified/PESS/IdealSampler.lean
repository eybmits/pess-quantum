module

public import PESS.ExcessProfile
public import PESS.ExcessFourier

@[expose] public section

/-!
# Composed exact analysis of the ideal excess law

This file connects the actual finite fibers of a map `σ : X → ZMod q`
to the real counting identities and the complex Fourier identities.
It proves normalization and a collision-mass lower bound for the exact
squared-excess law, including the profile recovered by Fourier inversion.

No quantum circuit, efficient state-preparation procedure, precision bound,
or algorithmic time/space guarantee is asserted here.
-/

namespace PESS.IdealSampler

open scoped BigOperators

variable {q : ℕ} [NeZero q] {X : Type*} [Fintype X]

/-- The actual modular fibers account for every input exactly once. -/
theorem population_multiplicity (σ : X → ZMod q) :
    ExcessProfile.population (ExcessFourier.multiplicity σ) = Fintype.card X := by
  have h := ExcessFourier.profile_sum σ
  simp only [ExcessFourier.profile] at h
  unfold ExcessProfile.population
  exact_mod_cast h

/-- Strict pigeonhole excess follows from the population, without a supplied guess. -/
theorem excess_pos_of_pigeonhole (σ : X → ZMod q)
    (hqX : q < Fintype.card X) :
    0 < ExcessProfile.excess (ExcessFourier.multiplicity σ) := by
  have h := ExcessProfile.population_add_holes (ExcessFourier.multiplicity σ)
  rw [population_multiplicity, ZMod.card] at h
  omega

omit [NeZero q] in
/-- The complex profile has exactly the real squared discrepancy used in counting. -/
theorem normSq_excessProfile (σ : X → ZMod q) (r : ZMod q) :
    Complex.normSq (ExcessFourier.excessProfile σ r) =
      ((ExcessFourier.multiplicity σ r : ℝ) - 1) ^ 2 := by
  simp [ExcessFourier.excessProfile, ExcessFourier.profile, Complex.normSq_apply, pow_two]

/-- Squared norm of the actual complex excess profile. -/
noncomputable def profileEnergy (σ : X → ZMod q) : ℝ :=
  ∑ r : ZMod q, Complex.normSq (ExcessFourier.excessProfile σ r)

theorem profileEnergy_eq_counting_energy (σ : X → ZMod q) :
    profileEnergy σ = ExcessProfile.energy (ExcessFourier.multiplicity σ) := by
  simp only [profileEnergy, ExcessProfile.energy, normSq_excessProfile]

theorem profileEnergy_pos (σ : X → ZMod q)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    0 < profileEnergy σ := by
  rw [profileEnergy_eq_counting_energy]
  exact ExcessProfile.energy_pos _ hF

/-- The exact squared-excess residue law. -/
noncomputable def idealLaw (σ : X → ZMod q) (r : ZMod q) : ℝ :=
  Complex.normSq (ExcessFourier.excessProfile σ r) / profileEnergy σ

theorem idealLaw_nonneg (σ : X → ZMod q) (r : ZMod q) :
    0 ≤ idealLaw σ r := by
  apply div_nonneg (Complex.normSq_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem idealLaw_sum_one (σ : X → ZMod q)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    ∑ r : ZMod q, idealLaw σ r = 1 := by
  simp only [idealLaw]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (profileEnergy_pos σ hF))

/-- At least half of the actual complex squared-excess mass is on colliding residues. -/
theorem collision_ratio_at_least_half (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    (1 : ℝ) / 2 ≤
      (∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity σ r then
        Complex.normSq (ExcessFourier.excessProfile σ r) else 0) /
      (∑ r : ZMod q, Complex.normSq (ExcessFourier.excessProfile σ r)) := by
  have hpop : Fintype.card (ZMod q) ≤
      ExcessProfile.population (ExcessFourier.multiplicity σ) := by
    simpa only [population_multiplicity, ZMod.card] using hqX
  simpa only [normSq_excessProfile, ExcessProfile.energy] using
    (ExcessProfile.collision_probability_at_least_half
      (ExcessFourier.multiplicity σ) hpop hF)

/-- The normalized ideal residue law gives a collision with probability at least one half. -/
theorem idealLaw_collision_probability (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    (1 : ℝ) / 2 ≤
      ∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity σ r then idealLaw σ r else 0 := by
  have h := collision_ratio_at_least_half σ hqX hF
  simpa only [idealLaw, profileEnergy, Finset.sum_div, ite_div, zero_div] using h

/-- Fourier inversion followed by squared-amplitude normalization has the same collision bound. -/
theorem inverse_fourier_collision_bound (σ : X → ZMod q)
    (hqX : q < Fintype.card X) :
    let v := ExcessFourier.inversePlus
      (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ))
    (1 : ℝ) / 2 ≤
      (∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity σ r then
        Complex.normSq (v r) else 0) /
      (∑ r : ZMod q, Complex.normSq (v r)) := by
  dsimp only
  rw [ExcessFourier.inverse_recovers_excess]
  exact collision_ratio_at_least_half σ hqX.le (excess_pos_of_pigeonhole σ hqX)

/-- The exact Fourier coefficient energy is q times the actual profile energy. -/
theorem fourier_mass (σ : X → ZMod q) :
    (∑ k : ZMod q,
      Complex.normSq (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ) k)) =
      (q : ℝ) * profileEnergy σ := by
  exact ExcessFourier.fourierPlus_parseval _

/-- A composed exact analysis for a finite map with positive excess and q at most its population.

The result supplies inversion, Fourier normalization, a genuine finite
probability law, and its collision mass. Efficient realization of this law
as a quantum algorithm is a separate theorem, not a premise hidden here.
-/
theorem ideal_sampler_analysis_of_excess (σ : X → ZMod q)
    (hqX : q ≤ Fintype.card X)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    ExcessFourier.inversePlus
        (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ)) =
      ExcessFourier.excessProfile σ ∧
    (∑ k : ZMod q,
      Complex.normSq (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ) k)) =
      (q : ℝ) * profileEnergy σ ∧
    (∀ r, 0 ≤ idealLaw σ r) ∧
    (∑ r : ZMod q, idealLaw σ r) = 1 ∧
    (1 : ℝ) / 2 ≤
      ∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity σ r then idealLaw σ r else 0 := by
  exact ⟨ExcessFourier.inverse_recovers_excess σ, fourier_mass σ,
    idealLaw_nonneg σ, idealLaw_sum_one σ hF,
    idealLaw_collision_probability σ hqX hF⟩

/-- Strict pigeonhole input discharges the positive-excess premise automatically. -/
theorem ideal_sampler_analysis (σ : X → ZMod q) (hqX : q < Fintype.card X) :
    ExcessFourier.inversePlus
        (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ)) =
      ExcessFourier.excessProfile σ ∧
    (∑ k : ZMod q,
      Complex.normSq (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ) k)) =
      (q : ℝ) * profileEnergy σ ∧
    (∀ r, 0 ≤ idealLaw σ r) ∧
    (∑ r : ZMod q, idealLaw σ r) = 1 ∧
    (1 : ℝ) / 2 ≤
      ∑ r : ZMod q, if 2 ≤ ExcessFourier.multiplicity σ r then idealLaw σ r else 0 :=
  ideal_sampler_analysis_of_excess σ hqX.le (excess_pos_of_pigeonhole σ hqX)

end PESS.IdealSampler
