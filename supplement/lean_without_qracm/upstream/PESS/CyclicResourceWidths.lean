module

public import PESS.NumericSamplerResources
public import PESS.DenseWholeCost

@[expose] public section

/-! # Polynomial encoded size of the actual cyclic padding

The auxiliary digit enlarges population by a polynomial factor in the
encoded bit length. This module bounds its literal bit-additive program,
including its coefficient width, before using the dense resource theorem.
-/

namespace PESS.CyclicResourceWidths

open scoped BigOperators
open CountingDigits CountingEncoding CountingCyclic CountingResource
open MainResourceBounds CoreResourceWidths StabilityProfile StabilityFourier

variable {q : ℕ} [NeZero q]

theorem representative_bits (digits : List (List (Place q))) :
    programBits (representative digits) = bitLength digits := by
  simp [programBits, representative, bitLength, List.map_map, Function.comp_def]

theorem representative_placeWidth (d : List (Place q)) :
    CountingBitAdditive.placeWidth (d.map (fun x => (x.1, (x.2.val : ℤ)))) ≤ d.length * q := by
  induction d with
  | nil => simp [CountingBitAdditive.placeWidth]
  | cons x xs ih =>
      have hx := x.2.val_lt
      simp only [List.map_cons, CountingBitAdditive.placeWidth, List.sum_cons,
        Int.natAbs_natCast, List.length_cons] at *
      nlinarith

theorem representative_width (digits : List (List (Place q))) :
    CountingBitAdditive.width (representative digits) ≤ bitLength digits * q := by
  induction digits with
  | nil => simp [CountingBitAdditive.width, representative, bitLength]
  | cons d ds ih =>
      have hd := representative_placeWidth d
      simp only [representative, List.map_cons, CountingBitAdditive.width, List.sum_cons,
        bitLength] at *
      nlinarith

theorem augmented_bits (digits : List (List (Place q))) (H : ℕ) :
    programBits (augmentedProgram digits H) = bitLength digits + (H - 1).size := by
  simp only [augmentedProgram, programBits, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    paddingDigit, ordinaryIntDigit_length, encodeBits_length]
  rw [← representative_bits digits]
  rfl

theorem augmented_width (digits : List (List (Place q))) (H : ℕ) :
    CountingBitAdditive.width (augmentedProgram digits H) ≤
      (bitLength digits + H) * q * 2 ^ H := by
  have hr := representative_width digits
  have hp := ordinaryPlaceWidth (q : ℤ) (encodeBits (H - 1).size (H - 1))
  simp only [encodeBits_length, Int.natAbs_natCast] at hp
  have hs : (H - 1).size ≤ H := (PrimeHashList.size_le_self _).trans (Nat.sub_le ..)
  have hp' : CountingBitAdditive.placeWidth (paddingDigit q H) ≤ H * q * 2 ^ H := by
    apply hp.trans
    gcongr
  have hr' : CountingBitAdditive.width (representative digits) ≤ bitLength digits * q * 2 ^ H := by
    apply hr.trans
    exact Nat.le_mul_of_pos_right _ (by positivity)
  simp only [augmentedProgram, CountingBitAdditive.width, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  change CountingBitAdditive.width (representative digits) +
    CountingBitAdditive.placeWidth (paddingDigit q H) ≤ _
  nlinarith only [hr', hp']

theorem augmented_power (digits : List (List (Place q))) (H b : ℕ) (hq : q ≤ 2 ^ b) :
    CountingBitAdditive.width (augmentedProgram digits H) ≤ 2 ^ (bitLength digits + 2 * H + b) := by
  apply (augmented_width digits H).trans
  calc
    _ ≤ 2 ^ (bitLength digits + H) * 2 ^ b * 2 ^ H := by
      gcongr
      exact Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- Public bit widths for cyclic padding, using only the original encoded
digit length and a binary bound on the modulus. -/
theorem padded_inputWidth (digits : List (List (Place q))) (b : ℕ) (hq : q ≤ 2 ^ b) :
    DenseWholeCost.inputWidth (augmentedProgram digits (paddingHeight digits)) ≤
      8 * bitLength digits + b + 30 := by
  let H := paddingHeight digits
  have hp := augmented_power digits H b hq
  have htw : 2 * CountingBitAdditive.width (augmentedProgram digits H) ≤
      2 ^ (bitLength digits + 2 * H + b + 1) := by rw [pow_succ]; omega
  have hs := counter_size htw
  have hb := augmented_bits digits H
  have hz : (H - 1).size ≤ H := (PrimeHashList.size_le_self _).trans (Nat.sub_le ..)
  have hH : H = 2 * (bitLength digits + 1) := rfl
  unfold DenseWholeCost.inputWidth CountingBitAdditive.keyBits
  change programBits (augmentedProgram digits H) +
    ((2 * CountingBitAdditive.width (augmentedProgram digits H)).size + 1) + 20 ≤ _
  omega

variable {X : Type*} {f : X → ℤ}

theorem description_bits (D : CoreProductEncoding.Description X f) :
    bitLength (ModularProductSolver.digits (q := q) D) = ∑ i, (D.radix i - 1).size := by
  simp [ModularProductSolver.digits, CountingWeighted.digits, CountingWeighted.reducedInput,
    CoreCountingTransport.descriptionInput, CoreCountingTransport.input,
    ordinaryBox, ordinaryDigit_length, bitLength, List.map_map, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, encodeBits_length]

theorem description_bits_le (D : CoreProductEncoding.Description X f) :
    bitLength (ModularProductSolver.digits (q := q) D) ≤
      (StabilityProfile.boxPopulation D.radix).log2 + D.dimension := by
  rw [description_bits]
  apply le_trans (b := RawCoefficientCost.roundsTotal D.radix)
  · rw [RawCoefficientCost.roundsTotal_eq D.radix (fun i => D.positive i)]
    apply Finset.sum_le_sum
    intro i _
    apply Nat.size_le.mpr
    exact (Nat.sub_le ..).trans_lt Nat.lt_log2_self
  · exact NumericSamplerResources.roundsTotal_le D.radix (fun i => D.positive i)

variable {m : ℕ}

theorem kernel_bits (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    bitLength (ModularProductSolver.digits (q := q) (IntegerAlgorithm.kernelDescription d a hd ha hpess)) ≤
      inputBits d a + 5 := by
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  have hb := description_bits_le (q := q) D
  have hM := kernelPopulation_lt_original_scale d a hd ha hpess
  have hN := population_le_pow_digitBits d
  have hpow : boxPopulation D.radix ≤ 2 ^ (digitBits d + 5) := by
    rw [kernelDescription_population, pow_add]
    norm_num
    omega
  have hl := CoreResourceExecution.log2_le_of_le_power _ _ hpow
  have hm := NumericSamplerResources.kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  change bitLength (ModularProductSolver.digits (q := q) D) ≤ _
  unfold inputBits
  omega

end PESS.CyclicResourceWidths
