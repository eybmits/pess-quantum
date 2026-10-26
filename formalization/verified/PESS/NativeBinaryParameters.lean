module

public import PESS.BinaryResourceBounds

@[expose] public section

/-! Binary PESS has at most `n` bits per positive weight under the strict
pigeonhole promise, allowing explicit polynomial factors in `n`. -/

namespace PESS.NativeBinaryExecution

open scoped BigOperators
open StabilityFourier StabilityProfile MainResourceBounds BinaryResourceBounds

variable (n : ℕ) (a : Fin n → ℕ)

theorem span : boxSpan (fun _ : Fin n => 2) a = ∑i, a i := by simp [boxSpan]

theorem promise (hpess : (∑i, a i) + 1 < 2 ^ n) :
    boxSpan (fun _ : Fin n => 2) a + 1 < boxPopulation (fun _ : Fin n => 2) := by
  simpa only [span, binary_population] using hpess

theorem input_length (hpess : (∑i, a i) + 1 < 2 ^ n) :
    inputBits (fun _ : Fin n => 2) a ≤ n ^ 2 + 3 * n + 1 := by
  have hsize (i : Fin n) : (a i).size ≤ n := by
    apply Nat.size_le.mpr
    have hi : a i ≤ ∑j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hs : (∑i, (a i).size) ≤ n * n := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsize i)
  have he : inputBits (fun _ : Fin n => 2) a = 3 * n + (∑i, (a i).size) + 1 := by
    have hs2 : (2 : ℕ).size = 2 := by decide
    simp only [inputBits, digitBits, hs2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  rw [he]
  nlinarith only [hs]

theorem input_polynomial (hpess : (∑i, a i) + 1 < 2 ^ n) :
    (inputBits (fun _ : Fin n => 2) a + 100) ^ 40 ≤ (n + 11) ^ 80 := by
  have hi : inputBits (fun _ : Fin n => 2) a + 100 ≤ (n + 11) ^ 2 := by
    have h := input_length n a hpess
    nlinarith
  have h := Nat.pow_le_pow_left hi 40
  simpa only [← pow_mul] using h

end PESS.NativeBinaryExecution
