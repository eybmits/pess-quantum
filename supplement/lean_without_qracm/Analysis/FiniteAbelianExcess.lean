import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import PESS.ExcessProfile

/-! Cancellation and normalization of the excess profile on a finite abelian
group. An input picks one index from each list, so repeated list values retain
their multiplicities. The Fourier identities use the positive sign convention. -/

namespace PESS.FiniteAbelianExcess

open scoped BigOperators
open Finset

noncomputable section
open Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

def multiplicity {X : Type*} [Fintype X] (value : X → G) (v : G) : ℕ :=
  (univ.filter fun x => value x = v).card

def profile (counts : G → ℕ) (v : G) : ℂ := (counts v : ℂ) - 1

def transform (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ v, χ v * f v

omit [AddCommGroup G] in
private theorem sum_multiplicity {X : Type*} [Fintype X] (value : X → G) :
    ExcessProfile.population (multiplicity value) = Fintype.card X := by
  unfold ExcessProfile.population
  have h (v : G) : multiplicity value v = ∑ x : X, if value x = v then 1 else 0 := by
    simp [multiplicity]
  simp_rw [h]
  rw [sum_comm]
  simp

private theorem count_transform {X : Type*} [Fintype X] (value : X → G) (χ : AddChar G ℂ) :
    (∑ v, χ v * (multiplicity value v : ℂ)) = ∑ x : X, χ (value x) := by
  have h (v : G) : (multiplicity value v : ℂ) =
      ∑ x : X, if value x = v then 1 else 0 := by
    simp [multiplicity]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

omit [Fintype G] in
private theorem char_sum {ι : Type*} (χ : AddChar G ℂ) (s : Finset ι) (a : ι → G) :
    χ (∑ i ∈ s, a i) = ∏ i ∈ s, χ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (x : ∀ i, Fin (d i)) : G :=
  ∑ i, a i (x i)

/-- Subtracting the constant-one profile changes only the trivial character.
At every other character the transform evaluates as a product of list sums. -/
theorem cancellation (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (χ : AddChar G ℂ) :
    transform (profile (multiplicity (value d a))) χ =
      if χ = 0 then ((∏ i, d i : ℕ) : ℂ) - Fintype.card G
      else ∏ i, ∑ j : Fin (d i), χ (a i j) := by
  simp only [transform, profile, mul_sub, mul_one, sum_sub_distrib,
    count_transform, AddChar.sum_eq_ite]
  by_cases h : χ = 0
  · simp [h, Fintype.card_pi]
  · simp only [h, ite_false, sub_zero, value, char_sum]
    simpa using
      (prod_univ_sum (fun i => (univ : Finset (Fin (d i)))) (fun i j => χ (a i j))).symm

omit [AddCommGroup G] [Fintype G] in
private theorem profile_norm (counts : G → ℕ) (v : G) :
    ‖profile counts v‖ = ((counts v - 1 : ℕ) : ℝ) + (if counts v = 0 then 1 else 0) := by
  rw [show profile counts v = (((counts v : ℝ) - 1 : ℝ) : ℂ) by simp [profile],
    Complex.norm_real, Real.norm_eq_abs]
  cases h : counts v with
  | zero => norm_num
  | succ n => simp

/-- The correct-scale uniform bound on the Fourier coefficients. -/
theorem transform_bound (counts : G → ℕ) (hpop : Fintype.card G ≤ ExcessProfile.population counts)
    (χ : AddChar G ℂ) : ‖transform (profile counts) χ‖ ≤ 2 * ExcessProfile.excess counts := by
  have hholes := ExcessProfile.holes_le_excess counts hpop
  calc
    _ ≤ ∑ v, ‖χ v * profile counts v‖ := norm_sum_le _ _
    _ = (ExcessProfile.excess counts : ℝ) + ExcessProfile.holes counts := by
      simp [χ.norm_apply, profile_norm, ExcessProfile.excess, ExcessProfile.holes,
        sum_add_distrib, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast (show ExcessProfile.excess counts + ExcessProfile.holes counts ≤
        2 * ExcessProfile.excess counts by omega)

private theorem dual_orthogonality (u v : G) :
    (∑ χ : AddChar G ℂ, χ u * (starRingEnd ℂ) (χ v)) =
      if u = v then (Fintype.card G : ℂ) else 0 := by
  simpa only [AddChar.map_sub_eq_div, div_eq_mul_inv, ← AddChar.inv_apply_eq_conj, sub_eq_zero]
    using AddChar.sum_apply_eq_ite (u - v)

/-- The unnormalized opposite-sign transform inverts the forward transform
up to the order of the group. -/
theorem inverse_sum (f : G → ℂ) (v : G) :
    (∑ χ : AddChar G ℂ, (starRingEnd ℂ) (χ v) * transform f χ) = Fintype.card G * f v := by
  simp only [transform, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u, (∑ χ : AddChar G ℂ, χ u * (starRingEnd ℂ) (χ v)) * f u := by
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      apply sum_congr rfl
      intro χ _
      ac_rfl
    _ = _ := by simp [dual_orthogonality, ite_mul]

/-- Parseval for the unnormalized transform on any finite abelian group. -/
theorem parseval (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (transform f χ)) =
      Fintype.card G * ∑ v, Complex.normSq (f v) := by
  let g (χ : AddChar G ℂ) := (starRingEnd ℂ) (transform f χ)
  have transposition (y : AddChar G ℂ → ℂ) :
      (∑ χ, transform f χ * y χ) = ∑ v, f v * ∑ χ, χ v * y χ := by
    simp only [transform, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro χ _
    ac_rfl
  have inner (v : G) : (∑ χ, χ v * g χ) = Fintype.card G * (starRingEnd ℂ) (f v) := by
    have h := congrArg (starRingEnd ℂ) (inverse_sum f v)
    simpa [g, map_sum, map_mul] using h
  have h := transposition g
  simp only [inner] at h
  have factor (v : G) : f v * ((Fintype.card G : ℂ) * (starRingEnd ℂ) (f v)) =
      (Fintype.card G : ℂ) * (f v * (starRingEnd ℂ) (f v)) := by ac_rfl
  simp only [factor, ← mul_sum, g, Complex.mul_conj] at h
  simpa using congrArg Complex.re h

omit [AddCommGroup G] [Fintype G] in
private theorem profile_energy (counts : G → ℕ) (v : G) :
    Complex.normSq (profile counts v) = ((counts v : ℝ) - 1)^2 := by
  simp [profile, Complex.normSq_apply, pow_two]

/-- With positive surplus the normalized inverse-Fourier law puts at least
half its mass on values with two distinct list-index representations. -/
theorem collision_probability (d : ι → ℕ) (a : ∀ i, Fin (d i) → G)
    (hpop : Fintype.card G ≤ ∏ i, d i)
    (hF : 0 < ExcessProfile.excess (multiplicity (value d a))) :
    let counts := multiplicity (value d a)
    (1 : ℝ) / 2 ≤
      (∑ v, if 2 ≤ counts v then Complex.normSq (profile counts v) else 0) /
      (∑ v, Complex.normSq (profile counts v)) := by
  have hpopulation : Fintype.card G ≤ ExcessProfile.population (multiplicity (value d a)) := by
    simpa only [sum_multiplicity, Fintype.card_pi, Fintype.card_fin] using hpop
  simpa only [profile_energy, ExcessProfile.energy] using
    ExcessProfile.collision_probability_at_least_half _ hpopulation hF

end
end PESS.FiniteAbelianExcess
