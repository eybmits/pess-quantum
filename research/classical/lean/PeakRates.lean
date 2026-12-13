import Peak
import PeakColumns

/-!
# Cardinality bounds for the pools before type tests

The first two levels and the full sixteen-row pool can be bounded by
sparsity alone. The middle two levels use the entropy constraint which
each child passed. Zero totals require a separate weighted count.
-/
namespace PESS.ClassicalBridge.Matrices.Peak
open ClassicalTree Classical Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100001

theorem pool0 (m : ℕ) : (pool m 0).card ≤ 2^(38604*m/100000+12) := by
  rw [pool, card_product]
  refine (Nat.mul_le_mul (half_card _) (half_card _)).trans ?_
  rw [← pow_add]
  have h := lengths m
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sparse_pool (m k : ℕ) :
    (pool m k).card ≤ 2^(38604*2^k*m/100000 + 12*2^k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one] using pool0 m
  | succ k ih =>
    rw [pool_succ_card]
    refine (Nat.pow_le_pow_left ((card_filter_le _ _).trans ih) _).trans ?_
    rw [← pow_mul, pow_succ]
    have he : 38604 * (2^k*2) * m = (38604 * 2^k * m)*2 := by ac_rfl
    rw [he, ← Nat.mul_assoc 12]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pool1 (m : ℕ) : (pool m 1).card ≤ 2^(77208*m/100000+24) :=
  sparse_pool m 1

theorem pool4 (m : ℕ) : (pool m 4).card ≤ 2^(617664*m/100000+192) :=
  sparse_pool m 4

theorem round_types (a b x : ℕ) (h : a^100000 ≤ b^100000 * 2^x) :
    a^2 ≤ b^2 * 2^(2*x/100000+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
  have H := Nat.pow_le_pow_left h 2
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at H
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 2 100000]
  exact H.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pool2 (m : ℕ) : (pool m 2).card ≤ (m+1)^18 * 2^(154262*m/100000+1) := by
  have ht := typed 1 77131 ((pool m 1).filter (passes 1))
    (fun v hv => (mem_filter.mp hv).2.1 rfl)
  rw [lengths] at ht
  have h := round_types _ _ _ ht
  rw [← pow_mul, ← Nat.mul_assoc 2] at h
  rw [pool_succ_card]
  exact h

theorem pool3 (m : ℕ) : (pool m 3).card ≤ (m+1)^162 * 2^(307858*m/100000+1) := by
  have ht := typed 2 153929 ((pool m 2).filter (passes 2))
    (fun v hv => (mem_filter.mp hv).2.2 rfl)
  rw [lengths] at ht
  have h := round_types _ _ _ ht
  rw [← pow_mul, ← Nat.mul_assoc 2] at h
  rw [pool_succ_card]
  exact h

/-! ## Weight of a sparse matrix with zero total -/

def quota (n : ℕ) := (59717*n+999999)/1000000

def mass {t u : ℕ} (k : ℕ) (v : Block t u k) :=
  ∏ i, ((column k v i).map digitWeight).prod

theorem mass_row {t u : ℕ} (v : Block t u 0) :
    mass 0 v = (∏ i, digitWeight (v.1 i)) * ∏ i, digitWeight (v.2 i) := by
  simp [mass, column, Fin.prod_univ_add]

theorem mass_pair {t u : ℕ} (k : ℕ) (v : Block t u (k+1)) :
    mass (k+1) v = mass k v.1 * mass k v.2 := by
  simp only [mass, column, List.map_append, List.prod_append, prod_mul_distrib]

theorem mass_lower {m : ℕ} (k : ℕ) (v : B m k) (hv : v ∈ pool m k) :
    let b := quota (left m) + quota (right m)
    (3076^m * 97^b)^(2^k) ≤ mass k v * (3076^b)^(2^k) := by
  dsimp only
  induction k with
  | zero =>
    rw [pool, mem_product] at hv
    have H := Nat.mul_le_mul
      (mass_one v.1 (quota (left m)) (mem_filter.mp hv.1).2)
      (mass_one v.2 (quota (right m)) (mem_filter.mp hv.2).2)
    rw [Fintype.card_fin,Fintype.card_fin] at H
    rw [mass_row, pow_zero, pow_one, pow_one, pow_add, pow_add]
    conv_lhs => lhs; rw [← lengths m, pow_add]
    exact le_trans (le_of_eq (by ac_rfl)) (H.trans (le_of_eq (by ac_rfl)))
  | succ k ih =>
    rw [pool, mem_product] at hv
    rw [mass_pair, pow_succ, pow_mul, pow_mul, sq, sq]
    exact (Nat.mul_le_mul (ih v.1 (mem_filter.mp hv.1).1)
      (ih v.2 (mem_filter.mp hv.2).1)).trans (le_of_eq (by ac_rfl))


def zeroWeight (z : Word 16) :=
  if ∑ i, sign (z i) = 0 then ∏ i, digitWeight (z i) else 0

theorem mass_zero {m : ℕ} (v : B m 4) (hv : v ∈ zeros m) :
    mass 4 v = ∏ i, zeroWeight (words 4 v i) := by
  apply prod_congr rfl
  intro i _
  have H := congrFun (mem_filter.mp hv).2 (Fin.cast (lengths m) i)
  have he : total 4 v i = 0 := by
    simpa only [differenceWord, Fin.cast_cast, Fin.cast_refl, id_eq, Pi.zero_apply] using H
  have hs : ∑ j, sign (words 4 v i j) = 0 := by
    rw [← column_sum, ← words_list, List.map_ofFn, List.sum_ofFn] at he
    exact he
  rw [← words_list, List.map_ofFn, List.prod_ofFn, zeroWeight]
  split
  · rfl
  · rename_i h; exact False.elim (h hs)

theorem mass_upper (m : ℕ) :
    (∑ v ∈ zeros m, mass 4 v) ≤ (∑ z, zeroWeight z)^m := by
  let f (z : Fin (left m + right m) → Word 16) := ∏ i, zeroWeight (z i)
  calc
    _ = ∑ z ∈ (zeros m).image (words 4), f z := by
      rw [sum_image (words_injective 4).injOn]
      exact sum_congr rfl fun v hv => mass_zero v hv
    _ ≤ ∑ z, f z := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      unfold f
      rw [← Fintype.prod_sum (fun (_ : Fin (left m + right m)) z => zeroWeight z),
          prod_const, card_univ, Fintype.card_fin, lengths]

theorem weighted_zero (m : ℕ) (hz : 2 * (∑ z, zeroWeight z) ≤ 3270^16) :
    let b := quota (left m) + quota (right m)
    ((zeros m).card * 2^m) * (3076^(m*16) * 97^(b*16)) ≤
      3270^(m*16) * 3076^(b*16) := by
  let b := quota (left m) + quota (right m)
  have hm : (zeros m).card * (3076^m * 97^b)^16 ≤
      (∑ z, zeroWeight z)^m * (3076^b)^16 := by
    calc
      _ = ∑ _v ∈ zeros m, (3076^m * 97^b)^16 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ zeros m, mass 4 v * (3076^b)^16 :=
          sum_le_sum (fun v hv => mass_lower 4 v (mem_filter.mp hv).1)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (mass_upper m)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hm
  have H := Nat.pow_le_pow_left hz m
  rw [mul_pow, ← pow_mul, Nat.mul_comm 16] at H
  dsimp only
  rw [Nat.mul_comm (zeros m).card, Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ hm).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ H

theorem zero_rate (m : ℕ) (hz : 2 * (∑ z, zeroWeight z) ≤ 3270^16) :
    (zeros m).card * 2^m ≤ 2^(617664*m/100000 + 192) := by
  have h := weighted_zero m hz
  dsimp only at h
  have hh := sparse_rate _ _ _ h
  apply (Nat.pow_le_pow_iff_left (by decide : 306 ≠ 0)).mp
  conv_rhs => rw [← pow_mul]
  apply hh.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold quota
  have H := lengths m
  omega

set_option pp.fullNames true
#print axioms pool0
#print axioms pool1
#print axioms pool2
#print axioms pool3
#print axioms pool4
#print axioms mass_lower
#print axioms mass_zero
#print axioms mass_upper
#print axioms weighted_zero
#print axioms zero_rate
end
end PESS.ClassicalBridge.Matrices.Peak
