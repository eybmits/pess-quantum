import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Lean.Elab.Tactic.Omega

/-! Pigeonhole existence for the actual subset-sum function.
No assertion about quantum runtime is made in this file. -/
namespace PESS
open Finset

theorem pigeonhole_equal_subset_sum (n : ℕ) (w : Fin n → ℕ)
    (h : (∑ i, w i) + 1 < 2^n) :
    ∃ A B : Finset (Fin n), A ≠ B ∧ ∑ i ∈ A, w i = ∑ i ∈ B, w i := by
  classical
  let f : Finset (Fin n) → Fin ((∑ i, w i) + 1) := fun A =>
    ⟨∑ i ∈ A, w i, Nat.lt_succ_of_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ A))⟩
  by_contra hn
  have hinj : Function.Injective f := by
    intro A B hf
    by_contra hAB
    exact hn ⟨A, B, hAB, congrArg Fin.val hf⟩
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_finset, Fintype.card_fin] at hc
  omega

theorem promised_pigeonhole_equal_subset_sum (n : ℕ) (w : Fin n → ℕ)
    (h : (∑ i, w i) < 2^n - 1) :
    ∃ A B : Finset (Fin n), A ≠ B ∧ ∑ i ∈ A, w i = ∑ i ∈ B, w i := by
  apply pigeonhole_equal_subset_sum n w
  omega

end PESS
