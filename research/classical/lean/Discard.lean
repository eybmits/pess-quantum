import Variance
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A nonzero integer difference fixes one weight. This gives both the
nonzero-root cost bound and the loss of atypical solutions on a full box. -/
namespace PESS.ClassicalSurvival.Box
noncomputable section
open Finset
variable {m U : ℕ}
abbrev Points (m U : ℕ) := Fin m → Fin U
abbrev Word (m : ℕ) := Fin m → ℤ

def dot (offset d : Word m) (x : Points m U) : ℤ :=
  ∑ j, (offset j + (x j).val) * d j

theorem unique_coordinate {offset d : Word m} {i : Fin m} (hn : d i ≠ 0)
    {x y : Points m U} (hx : dot offset d x = 0) (hy : dot offset d y = 0)
    (he : ∀ j, j ≠ i → x j = y j) : x = y := by
  funext j
  by_cases hj : j = i
  · subst j
    have H := hx.trans hy.symm
    unfold dot at H
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
      (fun j => (offset j + ((y j).val : ℤ)) * d j) (mem_univ i)] at H
    have hsum : ∑ j ∈ univ.erase i, (offset j + ((x j).val : ℤ)) * d j =
        ∑ j ∈ univ.erase i, (offset j + ((y j).val : ℤ)) * d j := by
      exact sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
    rw [hsum] at H
    have hi := add_left_cancel (mul_right_cancel₀ hn (add_left_cancel H))
    exact Fin.ext (by exact_mod_cast hi)
  · exact he j hj

/-- Fill the solved coordinate with an arbitrary digit. This encodes a
solution together with a digit injectively in the original box. -/
theorem count (offset d : Word m) (hd : d ≠ 0) (U : ℕ) [NeZero U] :
    Fintype.card {x : Points m U // dot offset d x = 0} * U ≤
      Fintype.card (Points m U) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let f : {x : Points m U // dot offset d x = 0} × Fin U → Points m U :=
    fun p => Function.update p.1.val i p.2
  have hf : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,k⟩ ⟨⟨y,hy⟩,l⟩ h
    have hkl : k = l := by simpa [f] using congrFun h i
    have hxy := unique_coordinate hi hx hy (fun j hj => by
      simpa [f, Function.update_of_ne hj] using congrFun h j)
    subst y l
    rfl
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem exact_fraction (offset d : Word m) (hd : d ≠ 0) (U : ℕ) [NeZero U] :
    avg (fun x : Points m U => if dot offset d x = 0 then (1 : ℝ) else 0) ≤ 1 / U := by
  have h : (0 : ℝ) < Fintype.card (Points m U) := by exact_mod_cast Fintype.card_pos
  unfold avg
  have hu : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne U)
  rw [div_le_div_iff₀ h hu, one_mul]
  have hc := count offset d hd U
  rw [Fintype.card_subtype] at hc
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

/-- Expected discarded solution mass is at most the unconditioned mass of
the discarded representations divided by U. R may also index *all* allowed
nonzero row sums, with unit weights, for the root match estimate. -/
theorem average_loss {R : Type} [Fintype R] (offset : Word m)
    (d : R → Word m) (nonzero : ∀ r, d r ≠ 0)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (U : ℕ) [NeZero U] :
    avg (fun x : Points m U =>
      ∑ r, if dot offset (d r) x = 0 then w r else 0) ≤ mass w / U := by
  unfold avg mass
  rw [sum_comm, div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_left (exact_fraction offset (d r) (nonzero r) U) (hw r)
  simpa only [avg, ← mul_div_assoc, mul_sum, mul_ite, mul_one, mul_zero] using h

set_option pp.fullNames true
#print axioms count
#print axioms exact_fraction
#print axioms average_loss
end
end PESS.ClassicalSurvival.Box
