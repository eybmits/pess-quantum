import Tree
import Mathlib.Tactic.Ring

/-! A rational generating function certificate for the sparse halves.
It needs no analytic approximations to log or entropy. -/
namespace PESS.ClassicalTree
open Finset Classical
noncomputable section
set_option exponentiation.threshold 1000
set_option maxHeartbeats 600000

def digitWeight (x : Fin 3) : ℕ := if x = 1 then 3076 else 97

theorem single : (∑ x : Fin 3, digitWeight x) = 3270 := by decide +kernel

theorem mass_all {I : Type} [Fintype I] [DecidableEq I] :
    (∑ x : I → Fin 3, ∏ i, digitWeight (x i)) = 3270^Fintype.card I := by
  rw [← Fintype.prod_sum (fun (_ : I) (x : Fin 3) => digitWeight x)]
  simp [single]

theorem mass_one {I : Type} [Fintype I] (x : I → Fin 3) (k : ℕ)
    (hx : (univ.filter fun i => x i ≠ 1).card ≤ k) :
    3076^Fintype.card I * 97^k ≤ (∏ i, digitWeight (x i)) * 3076^k := by
  classical
  let S := univ.filter (fun i => x i ≠ 1)
  let T := univ.filter (fun i => ¬ x i ≠ 1)
  have he : S.card + T.card = Fintype.card I := by
    simpa [S,T] using card_filter_add_card_filter_not (s := univ) (p := fun i => x i ≠ 1)
  have hf : (∏ i, digitWeight (x i)) = 97^S.card * 3076^T.card := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => x i ≠ 1)]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).2
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => ite_eq_left (not_not.mp (mem_filter.mp hi).2)
  change S.card ≤ k at hx
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [hf, ← he, pow_add, pow_add, pow_add]
  calc
    _ ≤ 3076^S.card * 3076^T.card * (97^S.card * 3076^l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by ring

theorem mass_bound (n : ℕ) :
    (half n).card * (3076^n * 97^((59717*n+999999)/1000000)) ≤
      3270^n * 3076^((59717*n+999999)/1000000) := by
  let k := (59717*n+999999)/1000000
  calc
    _ = ∑ _x ∈ half n, 3076^n * 97^k := by simp [k]
    _ ≤ ∑ x ∈ half n, (∏ i, digitWeight (x i)) * 3076^k := by
      refine sum_le_sum fun x hx => ?_
      simpa only [Fintype.card_fin] using mass_one x k (mem_filter.mp hx).2
    _ ≤ ∑ x : Word n, (∏ i, digitWeight (x i)) * 3076^k :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [← sum_mul]
      exact congrArg (· * 3076^k) (show (∑ x : Word n, ∏ i, digitWeight (x i)) = 3270^n by
        simpa only [Fintype.card_fin] using (mass_all (I := Fin n)))

theorem weight_rates :
    3270^306 ≤ 3076^306 * 2^27 ∧ 3076^306 ≤ 97^306 * 2^1526 := by
  set_option exponentiation.threshold 1600 in
  decide +kernel

theorem sparse_rate (c n k : ℕ) (h : c * (3076^n * 97^k) ≤ 3270^n * 3076^k) :
    c^306 ≤ 2^(27*n+1526*k) := by
  have ha := Nat.pow_le_pow_left weight_rates.1 n
  have hb := Nat.pow_le_pow_left weight_rates.2 k
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at ha
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hb
  have hs := Nat.pow_le_pow_left h 306
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hs
  rw [Nat.mul_comm n 306, Nat.mul_comm k 306] at hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3076^(306*n) * 97^(306*k) from Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
  apply hs.trans
  rw [pow_add]
  calc
    _ ≤ _ := Nat.mul_le_mul ha hb
    _ = _ := by ring

theorem half_card (n : ℕ) : (half n).card ≤ 2 ^ (38604*n/100000 + 6) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 306 ≠ 0)).mp
  conv_rhs => rw [← pow_mul]
  exact (sparse_rate _ _ _ (mass_bound n)).trans (Nat.pow_le_pow_right (by decide) (by omega))

set_option pp.fullNames true
#print axioms mass_one
#print axioms mass_all
#print axioms sparse_rate
#print axioms half_card
end
end PESS.ClassicalTree
