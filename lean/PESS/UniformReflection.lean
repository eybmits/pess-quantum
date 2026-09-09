import PESS.MemoryGate
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact uniform diffusion

The map `ψ ↦ 2 mean(ψ) - ψ` is the ideal reflection about the uniform vector.
This module proves its finite complex-state semantics. It does not assert an
efficient circuit for the reflection on an implicitly represented subset.
-/

namespace PESS.UniformReflection
open Finset

variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def mean (ψ : X → ℂ) : ℂ := (∑ x, ψ x) / Fintype.card X

noncomputable def reflect (ψ : X → ℂ) : X → ℂ := fun x => 2 * mean ψ - ψ x

theorem card_cast_ne_zero : (Fintype.card X : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem sum_reflect (ψ : X → ℂ) : (∑ x, reflect ψ x) = ∑ x, ψ x := by
  simp only [reflect, sum_sub_distrib, sum_const, nsmul_eq_mul, mean]
  have hn := card_cast_ne_zero (X := X)
  field_simp
  ring

theorem mean_reflect (ψ : X → ℂ) : mean (reflect ψ) = mean ψ := by
  unfold mean
  rw [sum_reflect]

theorem reflect_involutive (ψ : X → ℂ) : reflect (reflect ψ) = ψ := by
  funext x
  simp only [reflect, mean_reflect]
  ring

omit [Nonempty X] in
theorem reflect_add (ψ φ : X → ℂ) : reflect (ψ + φ) = reflect ψ + reflect φ := by
  funext x
  simp only [reflect, mean, Pi.add_apply, sum_add_distrib, add_div]
  ring

omit [Nonempty X] in
theorem reflect_smul (z : ℂ) (ψ : X → ℂ) : reflect (z • ψ) = z • reflect ψ := by
  funext x
  simp only [reflect, mean, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

noncomputable def inner (ψ φ : X → ℂ) : ℂ := ∑ x, star (ψ x) * φ x

theorem inner_reflect (ψ φ : X → ℂ) :
    inner (reflect ψ) (reflect φ) = inner ψ φ := by
  have hn := card_cast_ne_zero (X := X)
  simp only [inner, reflect, star_sub, star_mul, star_ofNat,
    sub_mul, mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← star_sum, mean, star_div₀, star_natCast]
  field_simp
  ring

theorem squaredNorm_reflect (ψ : X → ℂ) :
    MemoryGate.squaredNorm (reflect ψ) = MemoryGate.squaredNorm ψ := by
  apply Complex.ofReal_injective
  simpa only [MemoryGate.squaredNorm, inner, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self] using inner_reflect ψ ψ

end PESS.UniformReflection
