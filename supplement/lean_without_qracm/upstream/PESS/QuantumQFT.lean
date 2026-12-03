module

public import PESS.QuantumPreparation
public import PESS.QuantumPaddedExecution

@[expose] public section

/-!
# Exact Fourier unitaries for arbitrary positive modulus

Both normalized transforms are actual finite linear equivalences. The
inverse transform used by the execution proof is certified unitary in the
same representation as preparation. Finite-gate approximation for arbitrary
modulus is a separate synthesis obligation.
-/

namespace PESS.QuantumQFT

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution

variable {X : Type*} [Fintype X]

theorem mass_smul (c : ℂ) (v : State X) : mass (c • v) = Complex.normSq c * mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem mass_add_identity (u v : State X) :
    mass (u + v) = mass u + mass v + 2 * (overlap u v).re := by
  have h : (mass (u + v) : ℂ) =
      (mass u : ℂ) + overlap u v + (star (overlap u v) + (mass v : ℂ)) := by
    rw [← overlap_self, overlap_add_left, overlap_add_right, overlap_add_right,
      overlap_self, overlap_self, ← overlap_symm u v]
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem mass_add_I_identity (u v : State X) :
    mass (u + Complex.I • v) = mass u + mass v - 2 * (overlap u v).im := by
  rw [mass_add_identity, mass_smul, overlap_smul_right]
  simp only [Complex.normSq_I, one_mul, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

/-- For linear operators, exact Born-mass preservation implies full overlap preservation. -/
theorem overlap_preserved_of_mass (T : State X →ₗ[ℂ] State X)
    (hT : ∀ v, mass (T v) = mass v) (u v : State X) :
    overlap (T u) (T v) = overlap u v := by
  apply Complex.ext
  · have h := mass_add_identity (T u) (T v)
    rw [← map_add, hT, hT, hT] at h
    linarith [mass_add_identity u v]
  · have h := mass_add_I_identity (T u) (T v)
    rw [← map_smul, ← map_add, hT, hT, hT] at h
    linarith [mass_add_I_identity u v]

noncomputable def ofMassPreservingEquiv (T : State X ≃ₗ[ℂ] State X)
    (hT : ∀ v, mass (T v) = mass v) : Unitary X where
  toLinearEquiv := T
  preserves_overlap := overlap_preserved_of_mass T.toLinearMap hT

variable {q : ℕ} [NeZero q]

noncomputable def forwardQFT (v : ZMod q → ℂ) : ZMod q → ℂ :=
  (Real.sqrt q : ℂ)⁻¹ • ExcessFourier.fourierPlus v

theorem fourierPlus_smul (c : ℂ) (v : ZMod q → ℂ) :
    ExcessFourier.fourierPlus (c • v) = c • ExcessFourier.fourierPlus v := by
  funext k
  simp only [ExcessFourier.fourierPlus, map_smul, Pi.smul_apply]

theorem fourierPlus_add (u v : ZMod q → ℂ) :
    ExcessFourier.fourierPlus (u + v) = ExcessFourier.fourierPlus u + ExcessFourier.fourierPlus v := by
  funext k
  simp only [ExcessFourier.fourierPlus, map_add, Pi.add_apply]

theorem fourierPlus_dft (v : ZMod q → ℂ) :
    ExcessFourier.fourierPlus (ZMod.dft v) = (q : ℂ) • v := by
  funext k
  simp [ExcessFourier.fourierPlus, ZMod.dft_dft]

theorem inverseQFT_add (u v : ZMod q → ℂ) :
    inverseQFT (u + v) = inverseQFT u + inverseQFT v := by
  funext r
  simp only [inverseQFT, map_add, Pi.add_apply]
  ring

theorem inverse_forward (v : ZMod q → ℂ) : inverseQFT (forwardQFT v) = v := by
  rw [forwardQFT, inverseQFT_smul, inverseQFT_fourierPlus]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  have hq : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos q : (0 : ℝ) < q))
  field_simp

theorem forward_inverse (v : ZMod q → ℂ) : forwardQFT (inverseQFT v) = v := by
  have hi : inverseQFT v = (Real.sqrt q : ℂ)⁻¹ • ZMod.dft v := by
    funext r
    simp only [inverseQFT, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hi, forwardQFT, fourierPlus_smul, fourierPlus_dft]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  have hq : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos q : (0 : ℝ) < q))
  have hs : (Real.sqrt q : ℂ) ^ 2 = q := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  rw [← hs]
  field_simp

/-- The actual inverse transform in the ideal execution is a certified unitary. -/
noncomputable def inverseFourierUnitary : Unitary (ZMod q) :=
  ofMassPreservingEquiv
    { toFun := inverseQFT
      invFun := forwardQFT
      left_inv := forward_inverse
      right_inv := inverse_forward
      map_add' := inverseQFT_add
      map_smul' := by intro c v; exact inverseQFT_smul c v }
    inverseQFT_mass

theorem inverseFourierUnitary_apply (v : ZMod q → ℂ) :
    inverseFourierUnitary v = inverseQFT v := rfl

variable {R : ℕ}

open QuantumPaddedExecution

theorem prefixIndex_cast (hqR : q ≤ R) (j : Fin R) (hj : j.val < q) :
    prefixIndex hqR (j.val : ZMod q) = j := by
  apply Fin.ext
  simp [prefixIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

noncomputable def prefixForward (hqR : q ≤ R) (v : Fin R → ℂ) : Fin R → ℂ :=
  fun j => if j.val < q then
    forwardQFT (fun r => v (prefixIndex hqR r)) (j.val : ZMod q) else v j

theorem prefixForward_prefix (hqR : q ≤ R) (v : Fin R → ℂ) (r : ZMod q) :
    prefixForward hqR v (prefixIndex hqR r) = forwardQFT (fun r => v (prefixIndex hqR r)) r := by
  simp [prefixForward, prefixIndex, r.val_lt]

theorem prefix_forward_inverse (hqR : q ≤ R) (v : Fin R → ℂ) :
    prefixForward hqR (prefixQFT hqR v) = v := by
  funext j
  by_cases hj : j.val < q
  · simp only [prefixForward, hj, ↓reduceIte, prefixQFT_prefix, forward_inverse,
      prefixIndex_cast hqR j hj]
  · simp [prefixForward, prefixQFT, hj]

theorem prefix_inverse_forward (hqR : q ≤ R) (v : Fin R → ℂ) :
    prefixQFT hqR (prefixForward hqR v) = v := by
  funext j
  by_cases hj : j.val < q
  · simp only [prefixQFT, hj, ↓reduceIte, prefixForward_prefix, inverse_forward,
      prefixIndex_cast hqR j hj]
  · simp [prefixForward, prefixQFT, hj]

theorem prefixQFT_add (hqR : q ≤ R) (u v : Fin R → ℂ) :
    prefixQFT hqR (u + v) = prefixQFT hqR u + prefixQFT hqR v := by
  funext j
  by_cases hj : j.val < q
  · simp only [prefixQFT, hj, ↓reduceIte, Pi.add_apply]
    exact congrFun (inverseQFT_add (fun r => u (prefixIndex hqR r))
      (fun r => v (prefixIndex hqR r))) (j.val : ZMod q)
  · simp [prefixQFT, hj]

theorem prefixQFT_smul (hqR : q ≤ R) (c : ℂ) (v : Fin R → ℂ) :
    prefixQFT hqR (c • v) = c • prefixQFT hqR v := by
  funext j
  by_cases hj : j.val < q
  · simp only [prefixQFT, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    exact congrFun (inverseQFT_smul c (fun r => v (prefixIndex hqR r))) (j.val : ZMod q)
  · simp [prefixQFT, hj]

/-- The actual prefix Fourier operation is a certified finite-dimensional unitary. -/
noncomputable def prefixFourierUnitary (hqR : q ≤ R) : Unitary (Fin R) :=
  ofMassPreservingEquiv
    { toFun := prefixQFT hqR
      invFun := prefixForward hqR
      left_inv := prefix_forward_inverse hqR
      right_inv := prefix_inverse_forward hqR
      map_add' := prefixQFT_add hqR
      map_smul' := by intro c v; exact prefixQFT_smul hqR c v }
    (prefixQFT_mass hqR)

theorem prefixFourierUnitary_apply (hqR : q ≤ R) (v : Fin R → ℂ) :
    prefixFourierUnitary hqR v = prefixQFT hqR v := rfl

end PESS.QuantumQFT
