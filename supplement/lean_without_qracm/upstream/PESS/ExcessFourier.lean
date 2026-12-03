module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Exact Fourier identities for the PESS excess profile

This file proves the exact, finite mathematical identities behind the
manuscript's Fourier construction.  It does not assert efficient quantum
state preparation, a circuit for an arbitrary-modulus QFT, or a resource
bound.  Those are separate obligations.

Mathlib's `ZMod.dft` uses the negative exponential.  `fourierPlus` below
explicitly changes that convention to the manuscript's positive exponential.
All statements allow every positive modulus, including composite moduli and 1.
-/

namespace PESS.ExcessFourier

open Finset

variable {q : ℕ} [NeZero q]

/-- The unnormalized positive-exponent transform used in the manuscript. -/
noncomputable def fourierPlus (f : ZMod q → ℂ) : ZMod q → ℂ :=
  fun k => ZMod.dft f (-k)

/-- The inverse of the positive-exponent transform. -/
noncomputable def inversePlus (F : ZMod q → ℂ) : ZMod q → ℂ :=
  (q : ℂ)⁻¹ • ZMod.dft F

theorem fourierPlus_apply (f : ZMod q → ℂ) (k : ZMod q) :
    fourierPlus f k = ∑ r : ZMod q, ZMod.stdAddChar (r * k) * f r := by
  simp only [fourierPlus, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul]

/-- Subtracting functions commutes with the transform. -/
theorem fourierPlus_sub (f g : ZMod q → ℂ) :
    fourierPlus (f - g) = fourierPlus f - fourierPlus g := by
  ext k
  exact congrFun (map_sub (ZMod.dft (N := q) (E := ℂ)) f g) (-k)

/-- The all-one profile has only its zero Fourier coefficient. -/
theorem fourierPlus_one (k : ZMod q) :
    fourierPlus (fun _ : ZMod q => (1 : ℂ)) k =
      if k = 0 then (q : ℂ) else 0 := by
  rw [fourierPlus_apply]
  simp only [mul_one]
  by_cases hk : k = 0
  · simp [hk]
  · simpa [hk, ZMod.card] using
      (AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar q))

/-- The exact finite inverse recovers every complex profile. -/
theorem inversePlus_fourierPlus (f : ZMod q → ℂ) :
    inversePlus (fourierPlus f) = f := by
  unfold inversePlus fourierPlus
  rw [ZMod.dft_comp_neg, ZMod.dft_dft]
  ext r
  simp [Pi.smul_apply, NeZero.ne (q : ℂ)]

/-- Removing the ordinary one-per-residue profile changes only frequency zero. -/
theorem subtract_one_changes_only_zero (f : ZMod q → ℂ) (k : ZMod q) :
    fourierPlus (fun r => f r - 1) k =
      fourierPlus f k - if k = 0 then (q : ℂ) else 0 := by
  change fourierPlus (f - (fun _ => 1)) k = _
  rw [fourierPlus_sub]
  simp only [Pi.sub_apply, fourierPlus_one]

section Counts

variable {X : Type*} [Fintype X]

/-- The number of inputs taking a specified residue value. -/
noncomputable def multiplicity (σ : X → ZMod q) (r : ZMod q) : ℕ :=
  (Finset.univ.filter fun x => σ x = r).card

/-- The representation count regarded as a complex-valued profile. -/
noncomputable def profile (σ : X → ZMod q) : ZMod q → ℂ :=
  fun r => (multiplicity σ r : ℂ)

/-- Singleton fibers disappear; missing residues have value minus one. -/
noncomputable def excessProfile (σ : X → ZMod q) : ZMod q → ℂ :=
  fun r => profile σ r - 1

omit [NeZero q] in
theorem profile_eq_sum (σ : X → ZMod q) (r : ZMod q) :
    profile σ r = ∑ x : X, if σ x = r then (1 : ℂ) else 0 := by
  classical
  simp [profile, multiplicity]

theorem profile_sum (σ : X → ZMod q) :
    ∑ r : ZMod q, profile σ r = (Fintype.card X : ℂ) := by
  classical
  simp_rw [profile_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- Grouping an input-character sum by fibers gives the count transform. -/
theorem fourierPlus_profile (σ : X → ZMod q) (k : ZMod q) :
    fourierPlus (profile σ) k =
      ∑ x : X, ZMod.stdAddChar (σ x * k) := by
  classical
  rw [fourierPlus_apply]
  simp_rw [profile_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

/-- Exact coefficients of the excess profile, with no primality assumption. -/
theorem fourierPlus_excessProfile (σ : X → ZMod q) (k : ZMod q) :
    fourierPlus (excessProfile σ) k =
      if k = 0 then (Fintype.card X : ℂ) - (q : ℂ)
      else ∑ x : X, ZMod.stdAddChar (σ x * k) := by
  unfold excessProfile
  rw [subtract_one_changes_only_zero, fourierPlus_profile]
  by_cases hk : k = 0
  · subst k
    simp
  · simp [hk]

theorem inverse_recovers_excess (σ : X → ZMod q) :
    inversePlus (fourierPlus (excessProfile σ)) = excessProfile σ :=
  inversePlus_fourierPlus _

end Counts

section ProductFormula

variable {ι : Type*}

/-- Additive characters send finite sums to finite products. -/
theorem character_sum (s : Finset ι) (u : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, u i) =
      ∏ i ∈ s, ZMod.stdAddChar (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

variable [Fintype ι] [DecidableEq ι]

/-- A bounded-digit weighted sum; the digit sizes may be arbitrary naturals. -/
def boxSum (d : ι → ℕ) (a : ι → ZMod q) (x : ∀ i, Fin (d i)) : ZMod q :=
  ∑ i, a i * ((x i).val : ZMod q)

/-- The character sum factors into one finite geometric sum per digit. -/
theorem box_character_sum (d : ι → ℕ) (a : ι → ZMod q) (k : ZMod q) :
    (∑ x : ∀ i, Fin (d i), ZMod.stdAddChar (boxSum d a x * k)) =
      ∏ i, ∑ j : Fin (d i), ZMod.stdAddChar ((a i * (j.val : ZMod q)) * k) := by
  classical
  simp_rw [boxSum, Finset.sum_mul, character_sum]
  simpa using
    (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (d i))))
      (fun i j => ZMod.stdAddChar ((a i * (j.val : ZMod q)) * k))).symm

/-- The product formula for the exact representation-count transform. -/
theorem fourierPlus_box_profile (d : ι → ℕ) (a : ι → ZMod q) (k : ZMod q) :
    fourierPlus (profile (boxSum d a)) k =
      ∏ i, ∑ j : Fin (d i), ZMod.stdAddChar ((a i * (j.val : ZMod q)) * k) := by
  rw [fourierPlus_profile, box_character_sum]

/-- The manuscript's exact Fourier formula, including the changed DC term. -/
theorem fourierPlus_box_excess (d : ι → ℕ) (a : ι → ZMod q) (k : ZMod q) :
    fourierPlus (excessProfile (boxSum d a)) k =
      if k = 0 then ((∏ i, d i : ℕ) : ℂ) - (q : ℂ)
      else ∏ i, ∑ j : Fin (d i), ZMod.stdAddChar ((a i * (j.val : ZMod q)) * k) := by
  rw [fourierPlus_excessProfile]
  simp only [Fintype.card_pi, Fintype.card_fin]
  split_ifs <;> simp_all only [box_character_sum]

end ProductFormula

end PESS.ExcessFourier


namespace PESS.ExcessFourier

open Finset

variable {q : ℕ} [NeZero q]

/-- The standard finite character is conjugated by negating its argument. -/
theorem conjugate_character (r : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar r) = ZMod.stdAddChar (-r) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact NeZero.pos q
  simpa only [AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) r)

/-- Symmetry of the finite Fourier kernel gives a bilinear transposition identity. -/
theorem fourierPlus_bilinear (f g : ZMod q → ℂ) :
    (∑ k : ZMod q, fourierPlus f k * g k) =
      ∑ r : ZMod q, f r * fourierPlus g r := by
  simp_rw [fourierPlus_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm k r]
  ac_rfl

/-- Conjugating the input exchanges the two Fourier sign conventions. -/
theorem fourierPlus_conjugate (f : ZMod q → ℂ) :
    fourierPlus (fun r => (starRingEnd ℂ) (f r)) =
      fun k => (starRingEnd ℂ) (ZMod.dft f k) := by
  ext k
  simp only [fourierPlus_apply, ZMod.dft_apply, smul_eq_mul, map_sum,
    map_mul, conjugate_character, neg_neg]

/-- Composing the opposite-sign transforms multiplies the profile by q. -/
theorem dft_fourierPlus (f : ZMod q → ℂ) :
    ZMod.dft (fourierPlus f) = fun r => (q : ℂ) * f r := by
  unfold fourierPlus
  rw [ZMod.dft_comp_neg, ZMod.dft_dft]
  ext r
  simp

/-- The Fourier transform of the conjugate transformed profile. -/
theorem fourierPlus_conjugate_fourierPlus (f : ZMod q → ℂ) :
    fourierPlus (fun k => (starRingEnd ℂ) (fourierPlus f k)) =
      fun r => (q : ℂ) * (starRingEnd ℂ) (f r) := by
  rw [fourierPlus_conjugate, dft_fourierPlus]
  ext r
  simp

/-- Unnormalized finite Parseval identity, expressed with complex squared norms. -/
theorem fourierPlus_parseval (f : ZMod q → ℂ) :
    (∑ k : ZMod q, Complex.normSq (fourierPlus f k)) =
      (q : ℝ) * ∑ r : ZMod q, Complex.normSq (f r) := by
  have h := fourierPlus_bilinear f (fun k => (starRingEnd ℂ) (fourierPlus f k))
  rw [fourierPlus_conjugate_fourierPlus] at h
  have hfactor :
      (∑ r : ZMod q, f r * ((q : ℂ) * (starRingEnd ℂ) (f r))) =
        (q : ℂ) * ∑ r : ZMod q, f r * (starRingEnd ℂ) (f r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ac_rfl
  rw [hfactor] at h
  simp only [Complex.mul_conj] at h
  have hre := congrArg Complex.re h
  simpa using hre

end PESS.ExcessFourier


namespace PESS.ExcessFourier

open Finset

variable {q : ℕ} [NeZero q]

/-- Squared mass of an exactly scaled Fourier vector. -/
theorem fourierPlus_scaled_mass (f : ZMod q → ℂ) (c : ℂ) :
    (∑ k : ZMod q, Complex.normSq (fourierPlus f k / c)) =
      ((q : ℝ) * ∑ r : ZMod q, Complex.normSq (f r)) / Complex.normSq c := by
  simp_rw [Complex.normSq_div]
  rw [← Finset.sum_div, fourierPlus_parseval]

/-- The ideal (unclipped) flag mass in the manuscript's amplitude convention.

This is an algebraic normalization identity. It does not by itself assert
that the amplitudes admit an efficient preparation circuit, nor that clipping
is inactive for arbitrary B. The manuscript's correct-scale bound supplies
the latter condition separately.
-/
theorem ideal_flag_mass (f : ZMod q → ℂ) (B R : ℝ) (hR : 0 ≤ R) :
    (∑ k : ZMod q,
      Complex.normSq (fourierPlus f k / ((4 * B * Real.sqrt R : ℝ) : ℂ))) =
      ((q : ℝ) * ∑ r : ZMod q, Complex.normSq (f r)) / (16 * R * B ^ 2) := by
  rw [fourierPlus_scaled_mass, Complex.normSq_ofReal]
  have hden :
      (4 * B * Real.sqrt R) * (4 * B * Real.sqrt R) = 16 * R * B ^ 2 := by
    calc
      _ = 16 * B ^ 2 * (Real.sqrt R) ^ 2 := by ring
      _ = 16 * R * B ^ 2 := by rw [Real.sq_sqrt hR]; ring
  rw [hden]

end PESS.ExcessFourier
