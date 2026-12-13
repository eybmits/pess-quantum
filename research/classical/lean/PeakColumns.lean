import Types
import SparseCount
import TreeTrial

/-! The retained matrix is uniquely determined by its columns.
This permits direct application of the finite type-count estimates. -/
namespace PESS.ClassicalTree
open Finset Classical EmpiricalTypes
noncomputable section
set_option maxHeartbeats 900000
set_option exponentiation.threshold 100001

variable {t u : ℕ}

theorem column_injective (k : ℕ) :
    Function.Injective (column (t:=t) (u:=u) k) := by
  induction k with
  | zero =>
    intro x y he
    apply Prod.ext
    · funext i
      simpa [column] using congrFun he (Fin.castAdd u i)
    · funext i
      simpa [column] using congrFun he (Fin.natAdd t i)
  | succ k ih =>
    intro x y he
    have H (i : Fin (t+u)) := List.append_inj
      (show column k x.1 i ++ column k x.2 i = column k y.1 i ++ column k y.2 i
        from congrFun he i) ((column_length k x.1 i).trans (column_length k y.1 i).symm)
    exact Prod.ext (ih (funext fun i => (H i).1)) (ih (funext fun i => (H i).2))

def words (k : ℕ) (v : Block t u k) (i : Fin (t+u)) : Word (2^k) :=
  fun j => (column k v i).get (Fin.cast (column_length k v i).symm j)

theorem words_list (k : ℕ) (v : Block t u k) (i : Fin (t+u)) :
    List.ofFn (words k v i) = column k v i := by
  unfold words
  rw [← List.ofFn_congr (column_length k v i) (column k v i).get, List.ofFn_get]

theorem words_injective (k : ℕ) :
    Function.Injective (words (t:=t) (u:=u) k) := by
  intro x y he
  apply column_injective k
  funext i
  rw [← words_list, ← words_list, he]

theorem column_product {n r : ℕ} (f : Fin n → Word r) :
    (∏ y ∈ univ.image (fun i => List.ofFn (f i)),
      (univ.filter fun i => List.ofFn (f i) = y).card ^
        (100000 * (univ.filter fun i => List.ofFn (f i) = y).card)) =
    ∏ a, hist f a ^ (100000 * hist f a) := by
  rw [show (fun i => List.ofFn (f i)) = List.ofFn ∘ f from rfl, ← image_image,
    prod_image List.ofFn_injective.injOn]
  simp only [List.ofFn_injective.eq_iff]
  apply prod_subset (subset_univ _)
  intro x _ hx
  have hh : hist f x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact hx (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)
  change hist f x ^ (100000 * hist f x) = 1
  simp [hh]

theorem typed (k num : ℕ) (s : Finset (Block t u k))
    (h : ∀ v ∈ s, entropy (column k v) num) :
    s.card ^ 100000 ≤ ((t + u + 1) ^ (3 ^ (2^k))) ^ 100000 * 2 ^ (num * (t + u)) := by
  have H := entropy_test_bound (s.image (words k)) num 100000 (by decide)
  rw [card_image_iff.mpr (words_injective k).injOn] at H
  simp only [Word, Fintype.card_fun, Fintype.card_fin] at H
  apply H
  intro f hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  rw [← column_product]
  simpa only [words_list, entropy] using h v hv

set_option pp.fullNames true
#print axioms column_injective
#print axioms words_injective
#print axioms column_product
#print axioms typed
end
end PESS.ClassicalTree
