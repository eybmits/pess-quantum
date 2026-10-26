module
public import PESS.DenseAlgorithmCost
public import PESS.CountingRankerCost

@[expose] public section

namespace PESS.DenseAlgorithmPreprocessCost

open PESS.DenseAlgorithmParameters PESS.PrimeHashList

theorem generated_prime_table (S L ell : ℕ) (hS : 0 < S) (hL : 0 < L)
    (hSpow : S ≤ 2 ^ ell) :
    (PESS.PrimeHashCost.tableWithCost (listExponent (S * L))).2 ≤
      8192 * S * width ell L ^ 3 := by
  let j := listExponent (S * L)
  let W := width ell L
  have hW : 20 ≤ W := by unfold W width; omega
  have hW1 : 1 ≤ W := by omega
  have hP : primeRange j ≤ 64 * S * W ^ 2 := generated_range_le S L ell hS hL hSpow
  have hj : j ≤ W := by
    have h := prime_exponent_le S L ell hS hSpow
    unfold W width j
    omega
  have hJ : 2 ^ j ≤ primeRange j := by
    unfold primeRange
    exact Nat.pow_le_pow_right (by omega) (by unfold rangeExponent; omega)
  have hc : 40 * j + 105 ≤ 64 * W := by omega
  have hw := PESS.PrimeHashCost.table_work j
  have hm := Nat.mul_le_mul hc hP
  have hpow : W ^ 2 ≤ W ^ 3 := by nlinarith [Nat.mul_le_mul_right (W ^ 2) hW1]
  have hSp : 1 ≤ S * W ^ 3 := by
    simpa using Nat.mul_le_mul hS (Nat.one_le_pow 3 W hW1)
  have hpoly := Nat.mul_le_mul_left (128 * S) hpow
  change (PESS.PrimeHashCost.tableWithCost j).2 ≤ 8192 * S * W ^ 3
  nlinarith

theorem generated_selected (program : PESS.CountingBitAdditive.Program) (S L ell : ℕ)
    (hS : 0 < S) (hL : 0 < L) (hSpow : S ≤ 2 ^ ell)
    (hell : PESS.CountingResource.programBits program ≤ ell)
    (primes : Vector ℕ (2 ^ listExponent (S * L)))
    (hprimes : primes = primeTable (listExponent (S * L)))
    (z : PESS.DenseAlgorithmMixture.Choice (listExponent (S * L))) :
    (PESS.CountingRankerCost.selected program (listExponent (S * L)) primes hprimes z).2 ≤
      2048 * S * width ell L ^ 3 := by
  let W := width ell L
  have hW : 20 ≤ W := by unfold W width; omega
  have he : PESS.CountingResource.programBits program ≤ W := by unfold W width; omega
  have hP := generated_range_le S L ell hS hL hSpow
  have hw := PESS.CountingRankerCost.selected_work program (listExponent (S * L)) primes hprimes z
  have hm : 14 * PESS.CountingResource.programBits program * primeRange (listExponent (S * L)) +
      4 * primeRange (listExponent (S * L)) ≤ 1024 * S * W ^ 3 := by
    calc
      _ = (14 * PESS.CountingResource.programBits program + 4) *
          primeRange (listExponent (S * L)) := by ring
      _ ≤ (16 * W) * (64 * S * W ^ 2) := Nat.mul_le_mul (by omega) hP
      _ = _ := by ring
  have hW1 : 1 ≤ W := by omega
  have hpow : W ≤ W ^ 3 := by
    have hh := Nat.mul_le_mul_right W (Nat.one_le_pow 2 W hW1)
    nlinarith
  have hs := Nat.mul_le_mul_right (W ^ 3) hS
  change _ ≤ 2048 * S * W ^ 3
  nlinarith

end PESS.DenseAlgorithmPreprocessCost
