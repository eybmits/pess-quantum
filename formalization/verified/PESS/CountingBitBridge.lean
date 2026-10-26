module

public import PESS.CountingBitAdditive
public import PESS.CompactBoxSplit

@[expose] public section

open scoped BigOperators

namespace PESS.CountingBitBridge

open PESS.CountingEncoding PESS.CountingBitAdditive PESS.CompactBitSplit

/-- The same place coefficients, indexed from the least significant bit.
The recursive definition makes the reversal explicit and executable. -/
def coefficient : List (Bool × ℤ) → ℕ → ℤ
  | [], _ => 0
  | a :: as, j => if j < as.length then coefficient as j else if j = as.length then a.2 else 0

theorem coefficient_at (a : Bool × ℤ) (as : List (Bool × ℤ)) :
    coefficient (a :: as) as.length = a.2 := by simp [coefficient]

theorem coefficient_low (a : Bool × ℤ) (as : List (Bool × ℤ)) (j : ℕ) (hj : j < as.length) :
    coefficient (a :: as) j = coefficient as j := by simp [coefficient, hj]

theorem bitValue_mod (ell : ℕ) (c : ℕ → ℤ) (x : ℕ) :
    bitValue ell c (x % 2 ^ ell) = bitValue ell c x := by
  unfold bitValue
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  simp [Nat.testBit_mod_two_pow, hlt]

theorem leading_bit (ell x : ℕ) (hx : x < 2 ^ (ell + 1)) :
    x.testBit ell = decide (2 ^ ell ≤ x) := by
  by_cases h : 2 ^ ell ≤ x
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (by omega)]
    simp [h]

/-- Exact MSB-list / LSB-testBit equivalence on every valid encoded digit.
No approximation, sign assumption, or integer-weight restriction is used. -/
theorem placeKey_eq_bitValue (places : List (Bool × ℤ)) (x : ℕ)
    (hx : x < 2 ^ places.length) :
    placeKey places (encodeBits places.length x) = bitValue places.length (coefficient places) x := by
  induction places generalizing x with
  | nil => simp [placeKey, bitValue]
  | cons a as ih =>
      have hmod : x % 2 ^ as.length < 2 ^ as.length := Nat.mod_lt _ (by positivity)
      have hlead := leading_bit as.length x (by simpa only [List.length_cons] using hx)
      simp only [List.length_cons, encodeBits, placeKey]
      rw [ih _ hmod, bitValue_mod]
      unfold bitValue
      rw [Finset.sum_range_succ]
      have heq : (∑ j ∈ Finset.range as.length, if x.testBit j then coefficient (a :: as) j else 0) =
          ∑ j ∈ Finset.range as.length, if x.testBit j then coefficient as j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [coefficient_low a as j (Finset.mem_range.mp hj)]
      rw [heq, coefficient_at, hlead]
      omega

/-- The literal digit key splits at any power-of-two cut fitting its bit length. -/
theorem placeKey_split (places : List (Bool × ℤ)) (k x : ℕ)
    (hk : k ≤ places.length) (hx : x < 2 ^ places.length) :
    placeKey places (encodeBits places.length x) =
      bitValue k (coefficient places) (x % 2 ^ k) +
      bitValue (places.length - k) (fun j => coefficient places (k + j)) (x / 2 ^ k) := by
  rw [placeKey_eq_bitValue places x hx]
  have h := bitValue_split places.length k (coefficient places) hk
    (x % 2 ^ k) (x / 2 ^ k) (Nat.mod_lt _ (by positivity))
  rwa [Nat.mod_add_div] at h

end PESS.CountingBitBridge
