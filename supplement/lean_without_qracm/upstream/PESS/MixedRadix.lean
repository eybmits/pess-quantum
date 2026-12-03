module

public import PESS.RankWindow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Exact mixed-radix indexing

The explicit natural-number rank formula is the same map as mathlib's
`finPiFinEquiv`. In particular it is a bijection onto `[0,N)`; this module
connects that fact to the integer reference rank used in the manuscript.
-/

open scoped BigOperators

namespace PESS.MixedRadix

open PESS.CarryCore PESS.RankWindow

variable {m : ℕ}

/-- The bounded digit subtype is constructively equivalent to a dependent
product of finite digit types. -/
def digitEquiv (d : Fin m → ℕ) : DigitBox d ≃ (∀ i, Fin (d i)) where
  toFun x i := ⟨x.val i, x.property i⟩
  invFun x := ⟨fun i => (x i).val, fun i => (x i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual executable quotient-and-remainder mixed-radix equivalence. -/
def rankEquiv (d : Fin m → ℕ) : DigitBox d ≃ Fin (∏ i, d i) :=
  (digitEquiv d).trans finPiFinEquiv

theorem prefix_product (d : Fin m → ℕ) (i : Fin m) :
    (∏ j : Fin i.val, d (Fin.castLE i.is_lt.le j)) =
      ∏ j ∈ Finset.univ.filter (fun j => j < i), d j := by
  apply Finset.prod_bij (fun j _ => Fin.castLE i.is_lt.le j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.isLt
  · intro j hj k hk heq
    exact Fin.ext (congrArg (fun q : Fin m => q.val) heq)
  · intro j hj
    have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, hji⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro j hj
    rfl

/-- Rank agrees exactly with the manuscript's sum of digit times place value. -/
theorem rankEquiv_eq_mixedRank (d : Fin m → ℕ) (x : DigitBox d) :
    ((rankEquiv d x).val : ℤ) = mixedRank d x := by
  change ((finPiFinEquiv (digitEquiv d x)).val : ℤ) = _
  rw [finPiFinEquiv_apply]
  rw [Nat.cast_sum]
  unfold mixedRank weightedSum mixedPlace
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_mul, prefix_product]
  simp [digitEquiv, mul_comm]

theorem mixedRank_nonneg (d : Fin m → ℕ) (x : DigitBox d) :
    0 ≤ mixedRank d x := by
  rw [← rankEquiv_eq_mixedRank]
  exact Int.natCast_nonneg _

theorem mixedRank_lt_population (d : Fin m → ℕ) (x : DigitBox d) :
    mixedRank d x < (∏ i, d i : ℕ) := by
  rw [← rankEquiv_eq_mixedRank]
  exact_mod_cast (rankEquiv d x).isLt

theorem mixedRank_injective (d : Fin m → ℕ) :
    Function.Injective (mixedRank d) := by
  intro x y h
  apply (rankEquiv d).injective
  apply Fin.ext
  have hc : ((rankEquiv d x).val : ℤ) = ((rankEquiv d y).val : ℤ) := by
    simpa only [rankEquiv_eq_mixedRank] using h
  exact_mod_cast hc

/-- Every natural rank below the population has one valid digit vector. -/
theorem exists_unique_rank (d : Fin m → ℕ) (r : ℕ)
    (hr : r < ∏ i, d i) :
    ∃! x : DigitBox d, mixedRank d x = (r : ℤ) := by
  let x := (rankEquiv d).symm ⟨r, hr⟩
  refine ⟨x, ?_, ?_⟩
  · change mixedRank d x = (r : ℤ)
    rw [← rankEquiv_eq_mixedRank]
    simp [x]
  · intro y hy
    apply mixedRank_injective d
    rw [hy, ← rankEquiv_eq_mixedRank]
    simp [x]

theorem digitBox_card (d : Fin m → ℕ) :
    Nat.card (DigitBox d) = ∏ i, d i := by
  rw [Nat.card_congr (rankEquiv d)]
  simp

end PESS.MixedRadix
