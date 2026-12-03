import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Near-binary structure for the actual finite set of integer subset sums. -/
namespace PESS.IntegerStructure

open scoped BigOperators

variable {n : ℕ}

def value (a : Fin n → ℕ) (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, a i

def support (a : Fin n → ℕ) := Finset.univ.image (value a)

def total (a : Fin n → ℕ) := ∑ i, a i

def deficit (a : Fin n → ℕ) := 2^n - (support a).card

def holes (a : Fin n → ℕ) := (Finset.range (total a+1) \ support a).card

def offset (a : Fin n → ℕ) (i : Fin n) : ℤ := (a i:ℤ) - 2 ^ (i:ℕ)

def distance (a : Fin n → ℕ) : ℤ := ∑ i, |offset a i|

def spanError (a : Fin n → ℕ) : ℤ := (total a:ℤ) + 1 - 2^n

theorem support_card_le (a : Fin n → ℕ) : (support a).card ≤ 2^n := by
  exact (Finset.card_image_le).trans (by simp)

theorem support_in_range (a : Fin n → ℕ) : support a ⊆ Finset.range (total a+1) := by
  intro v hv
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by simp))

theorem holes_eq (a : Fin n → ℕ) :
    (holes a:ℤ) = (deficit a:ℤ) + spanError a := by
  have h := Finset.card_sdiff_add_card_inter (Finset.range (total a+1)) (support a)
  rw [Finset.inter_eq_right.mpr (support_in_range a), Finset.card_range] at h
  change holes a + (support a).card = total a + 1 at h
  unfold deficit spanError
  rw [Nat.cast_sub (support_card_le a)]
  push_cast
  omega

/-- Every attained sum below aᵢ uses only positions strictly before i.
The count is bounded by the full powerset of those positions. -/
theorem small_values (a : Fin n → ℕ) (ha : Monotone a) (i : Fin n) :
    ((Finset.range (a i)) ∩ support a).card ≤ 2^(i:ℕ) := by
  let low := (Finset.Iio i).powerset
  have sub : Finset.range (a i) ∩ support a ⊆ low.image (value a) := by
    intro v hv
    obtain ⟨hlt,hs⟩ := Finset.mem_inter.mp hv
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨s,Finset.mem_powerset.mpr ?_,rfl⟩
    intro j hj
    apply Finset.mem_Iio.mpr
    by_contra! h
    have H := Finset.single_le_sum (f:=a) (fun k _ => Nat.zero_le (a k)) hj
    exact (Nat.not_le_of_lt (Finset.mem_range.mp hlt)) ((ha h).trans H)
  calc
    _ ≤ (low.image (value a)).card := Finset.card_le_card sub
    _ ≤ low.card := Finset.card_image_le
    _ = _ := by simp [low, Fin.card_Iio]

theorem offset_le_holes (a : Fin n → ℕ) (ha : Monotone a) (i : Fin n) :
    offset a i ≤ (holes a:ℤ) := by
  have ai : a i ≤ total a := Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) (Finset.mem_univ i)
  have sub := Finset.sdiff_subset_sdiff_left (support a)
    (Finset.range_mono (show a i ≤ total a + 1 by omega))
  have h := Finset.card_sdiff_add_card_inter (Finset.range (a i)) (support a)
  rw [Finset.card_range] at h
  have H : (Finset.range (a i) \ support a).card ≤ holes a := Finset.card_le_card sub
  have hn : a i ≤ holes a + 2^(i:ℕ) := h ▸ Nat.add_le_add H (small_values a ha i)
  have hz : (a i:ℤ) ≤ (holes a:ℤ) + 2^(i:ℕ) := by exact_mod_cast hn
  unfold offset
  omega

theorem sum_offset (a : Fin n → ℕ) : ∑ i, offset a i = spanError a := by
  simp only [offset, Finset.sum_sub_distrib, spanError, total, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℤ)^i) n]
  have h := geom_sum_mul (2:ℤ) n
  norm_num at h
  omega

/-- Manuscript structural lemma, without a pigeonhole promise. -/
theorem sorted_structure (a : Fin n → ℕ) (ha : Monotone a) :
    distance a ≤ 2 * (n:ℤ) * ((deficit a:ℤ)+spanError a) - spanError a := by
  rw [← holes_eq]
  have step (i : Fin n) : |offset a i| ≤ 2*(holes a:ℤ) - offset a i := by
    have hi := offset_le_holes a ha i
    exact abs_le.mpr ⟨by omega,by omega⟩
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_offset] at h
  unfold distance
  linarith

theorem pess_distance (a : Fin n → ℕ) (ha : Monotone a) (hp : total a + 1 < 2^n) :
    distance a ≤ (2*(n:ℤ)+1) * (deficit a:ℤ) := by
  have e : spanError a ≤ 0 := by
    have H : (total a:ℤ) + 1 < 2^n := by exact_mod_cast hp
    unfold spanError
    omega
  have low := holes_eq a
  have h := sorted_structure a ha
  have he := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 2*n by positivity) e
  nlinarith [show (0:ℤ) ≤ holes a by positivity]
end PESS.IntegerStructure
