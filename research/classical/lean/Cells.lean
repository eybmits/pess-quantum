import Variance
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-!
For regular pairs, once a parity and a cell are fixed, the remaining
congruence map is affine. Surjectivity makes the count of each residue
identical. Only the points excluded by the solved pivot ranges can affect
the upper bound. This file treats the averaging part of that argument.
-/
namespace PESS.ClassicalSurvival.Cells
noncomputable section
open Finset
variable {X L : Type} [Fintype X] [Fintype L] [AddCommGroup X]
  [AddCommGroup L] [DecidableEq L]

omit [Fintype L] in
/-- Every equation on an affine translate of a surjective homomorphism
has exactly the same number of solutions. -/
theorem equal_fibres (f : X →+ L) (hf : Function.Surjective f) (s t : L) :
    (∑ x : X, if f x = s then (1:ℝ) else 0) =
    (∑ x : X, if f x = t then (1:ℝ) else 0) := by
  obtain ⟨a, ha⟩ := hf (t - s)
  let e : X ≃ X := ⟨fun x => x + a, fun x => x - a, fun x => add_sub_cancel_right x a,
    fun x => sub_add_cancel x a⟩
  apply Fintype.sum_equiv e
  intro x
  have H : f (e x) = t ↔ f x = s := by
    change f (x + a) = t ↔ _
    rw [map_add, ha, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm (f x), add_right_inj]
  simp only [H]

theorem uniform (f : X →+ L) (hf : Function.Surjective f) (t : L) :
    (Fintype.card L : ℝ) * (∑ x : X, if f x = t then (1:ℝ) else 0) = Fintype.card X := by
  calc
    _ = ∑ _s : L, ∑ x : X, if f x = t then (1:ℝ) else 0 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ s : L, ∑ x : X, if f x = s then (1:ℝ) else 0 :=
      sum_congr rfl fun s _ => equal_fibres f hf t s
    _ = _ := by rw [sum_comm]; simp

/-- Summation over the free coordinates in one parity class. An inadmissible
parity can be handled by setting the constant upper envelope c to zero. -/
theorem boundary (f : X →+ L) (hf : Function.Surjective f) (t : L)
    (w : X → ℝ) (c : ℝ) (hw : ∀ x, w x ≤ c) :
    (Fintype.card L : ℝ) * avg (fun x => if f x = t then w x else 0) - avg w ≤
      avg (fun x => c - w x) := by
  have h : avg (fun x => if f x = t then w x else 0) ≤
      avg (fun x => if f x = t then c else 0) := by
    apply avg_mono
    intro x
    split
    · exact hw x
    · exact le_rfl
  have hc : (Fintype.card L : ℝ) * avg (fun x => if f x = t then c else 0) =
      avg (fun _ : X => c) := by
    unfold avg
    rw [← mul_div_assoc]
    congr 1
    calc
      _ = (Fintype.card L : ℝ) * ((∑ x : X, if f x = t then (1:ℝ) else 0) * c) := by
        simp only [sum_mul, ite_mul, one_mul, zero_mul]
      _ = _ := by rw [← mul_assoc, uniform f hf, sum_const, card_univ, nsmul_eq_mul]
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card L))
  rw [hc] at h'
  have hr : avg (fun x => c - w x) = avg (fun _ : X => c) - avg w := by
    simp only [avg, sum_sub_distrib, sub_div]
  rw [hr]
  linarith only [h']

set_option pp.fullNames true
#print axioms equal_fibres
#print axioms uniform
#print axioms boundary
end
end PESS.ClassicalSurvival.Cells
