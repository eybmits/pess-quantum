module
public import PESS.DenseAlgorithmMixture
public import PESS.CountingResource
public import PESS.DenseAlgorithmDirect

@[expose] public section

/-!
# Uniform resource bounds for the actual dense parameters

The bounds apply to every attempted prime/label and every positive threshold,
including bad bins. Good-bin promises affect success, never the running cap.
-/

namespace PESS.DenseAlgorithmParameters

open PESS.DenseAlgorithmMixture PESS.PrimeHashList PESS.SearchBudget

/-- A polynomial bookkeeping parameter formed from encoded input lengths. -/
def width (ell L : ℕ) : ℕ := ell + L + 20

theorem product_size_le (S L ell : ℕ) (hS : 0 < S) (hSpow : S ≤ 2 ^ ell) :
    (S * L).size ≤ ell + L := by
  have hL := Nat.lt_size_self L
  have hmul : S * L < S * 2 ^ L.size := Nat.mul_lt_mul_of_pos_left hL hS
  have hupper : S * 2 ^ L.size ≤ 2 ^ ell * 2 ^ L.size := Nat.mul_le_mul_right _ hSpow
  have hpow : S * L < 2 ^ (ell + L.size) := by rw [pow_add]; exact hmul.trans_le hupper
  have hs := Nat.size_le.mpr hpow
  have hls := PESS.PrimeHashList.size_le_self L
  omega

theorem prime_exponent_le (S L ell : ℕ) (hS : 0 < S) (hSpow : S ≤ 2 ^ ell) :
    listExponent (S * L) ≤ ell + L :=
  (Nat.size_le_size (Nat.sub_le _ _)).trans (product_size_le S L ell hS hSpow)

theorem generated_range_le (S L ell : ℕ) (hS : 0 < S) (hL : 0 < L) (hSpow : S ≤ 2 ^ ell) :
    primeRange (listExponent (S * L)) ≤ 64 * S * width ell L ^ 2 := by
  have hp := rounded_primeRange_bound (S * L) (Nat.mul_pos hS hL)
  have hs := product_size_le S L ell hS hSpow
  have hLw : L ≤ width ell L := by unfold width; omega
  have hsw : (S * L).size + 1 ≤ width ell L := by unfold width; omega
  calc
    _ ≤ 64 * (S * L) * ((S * L).size + 1) := hp
    _ ≤ 64 * S * width ell L ^ 2 := by
      have hmul := Nat.mul_le_mul hLw hsw
      have hscale := Nat.mul_le_mul_left (64 * S) hmul
      nlinarith

theorem generated_samples_le (S L ell : ℕ) (hS : 0 < S) (hL : 0 < L) (hSpow : S ≤ 2 ^ ell) :
    sampleSize (listExponent (S * L)) ≤ 65536 * S * width ell L ^ 2 := by
  have h := generated_range_le S L ell hS hL hSpow
  unfold sampleSize
  nlinarith

theorem generated_repetitions_le (S L ell : ℕ) (hS : 0 < S) (hL : 0 < L) (hSpow : S ≤ 2 ^ ell) :
    repetitions (listExponent (S * L)) S ≤ 16640 * width ell L ^ 2 := by
  have hp := generated_range_le S L ell hS hL hSpow
  have hd : primeRange (listExponent (S * L)) / S ≤ 64 * width ell L ^ 2 := by
    apply (Nat.div_le_div_right hp).trans
    rw [show 64 * S * width ell L ^ 2 = (64 * width ell L ^ 2) * S by ring,
      Nat.mul_div_cancel _ hS]
  have hw : 1 ≤ width ell L ^ 2 := Nat.one_le_pow _ _ (by unfold width; omega)
  unfold repetitions
  nlinarith

theorem sampleSize_power_two (j : ℕ) : sampleSize j = 2 ^ (rangeExponent j + 10) := by
  unfold sampleSize primeRange
  rw [pow_add]
  norm_num
  ring

theorem sampleSize_plus_size (j : ℕ) : (sampleSize j + 1).size ≤ 2 * j + 17 := by
  have hsmall : sampleSize j + 1 ≤ 2 ^ (rangeExponent j + 11) := by
    rw [sampleSize_power_two]
    have hp : 1 ≤ 2 ^ (rangeExponent j + 10) := Nat.one_le_pow _ _ (by omega)
    have heq : 2 ^ (rangeExponent j + 11) = 2 ^ (rangeExponent j + 10) * 2 := by
      rw [show rangeExponent j + 11 = (rangeExponent j + 10) + 1 by omega, pow_succ]
    rw [heq]
    omega
  have hs := PESS.CountingResource.counter_size hsmall
  have hj := PESS.PrimeHashList.size_le_self (j + 1)
  unfold rangeExponent at hs
  omega

theorem generated_rejectionCap_le (S L ell : ℕ) (hS : 0 < S) (hSpow : S ≤ 2 ^ ell) :
    PESS.DenseAlgorithmRejection.rejectionCap (sampleSize (listExponent (S * L))) ≤
      8 * width ell L := by
  have hs := sampleSize_plus_size (listExponent (S * L))
  have hj := prime_exponent_le S L ell hS hSpow
  unfold PESS.DenseAlgorithmRejection.rejectionCap width
  omega

/-- The padded search bound is controlled without any promise about the sampled bin. -/
theorem searchBound_upper (M S : ℕ) (hS : 0 < S) (hSM : S ≤ M) :
    (searchBound M S : ℝ) ≤ 128 * (M : ℝ) / S := by
  have hd : ((M / S : ℕ) : ℝ) ≤ (M : ℝ) / S := Nat.cast_div_le
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hm : (1 : ℝ) ≤ (M : ℝ) / S := by
    apply (le_div_iff₀ hs).mpr
    simpa using (show (S : ℝ) ≤ M by exact_mod_cast hSM)
  simp only [searchBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc]
  nlinarith

/-- An unconditional cap for the actual bin search, including failed parameter guesses. -/
theorem binCap_upper (M S Δ : ℕ) (hS : 0 < S) (hSM : S ≤ M) (hΔ : 0 < Δ) :
    (rationalCap (searchBound M S) (numerator S Δ) M : ℝ) ≤
      24 * (M : ℝ) / (S * Real.sqrt Δ) + 4 := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hm : (0 : ℝ) ≤ M := by positivity
  have hroot : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hd
  have hb := searchBound_upper M S hS hSM
  have hc := rationalCap_upper (searchBound M S) (numerator S Δ) M
    (by unfold numerator; positivity)
  have hrat : ((searchBound M S * M : ℕ) : ℝ) / (numerator S Δ : ℝ) ≤
      (6 * (M : ℝ) / (S * Real.sqrt Δ)) ^ 2 := by
    simp only [Nat.cast_mul, numerator, Nat.cast_ofNat]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * S * Δ)).mpr
    have heq : (6 * (M : ℝ) / (S * Real.sqrt Δ)) ^ 2 * (4 * S * Δ) = 144 * (M : ℝ) ^ 2 / S := by
      field_simp
      nlinarith [Real.sq_sqrt hd.le]
    rw [heq]
    have hx := mul_le_mul_of_nonneg_right hb hm
    calc
      _ ≤ 128 * (M : ℝ) ^ 2 / S := by convert hx using 1; ring
      _ ≤ 144 * (M : ℝ) ^ 2 / S := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 144) (sq_nonneg (M : ℝ))) hs.le
  have hnonneg : 0 ≤ 6 * (M : ℝ) / (S * Real.sqrt Δ) := by positivity
  have hr := Real.sqrt_le_sqrt hrat
  rw [Real.sqrt_sq hnonneg] at hr
  calc
    _ ≤ 4 * Real.sqrt (((searchBound M S * M : ℕ) : ℝ) / (numerator S Δ : ℝ)) + 4 := hc
    _ ≤ 4 * (6 * (M : ℝ) / (S * Real.sqrt Δ)) + 4 := by linarith
    _ = _ := by ring

/-- The direct compact-pair cap costs only O(S) under the dense promise. -/
theorem directCap_upper (M R S Δ : ℕ) (hΔ : 0 < Δ)
    (hR : R * S ≤ 4 * M) (hdense : M ≤ S * Δ) :
    (rationalCap (M * R) (Δ ^ 2) S : ℝ) ≤ 8 * S + 4 := by
  have hc := rationalCap_upper (M * R) (Δ ^ 2) S (by positivity)
  have hd : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hprod : (((M * R) * S : ℕ) : ℝ) ≤ 4 * (S : ℝ) ^ 2 * Δ ^ 2 := by
    have hn : M * R * S ≤ 4 * (S * Δ) ^ 2 := by nlinarith
    have hnr : (((M * R) * S : ℕ) : ℝ) ≤ 4 * ((S : ℝ) * Δ) ^ 2 := by exact_mod_cast hn
    nlinarith [hnr]
  have hrat : (((M * R) * S : ℕ) : ℝ) / (Δ ^ 2 : ℕ) ≤ (2 * (S : ℝ)) ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Δ ^ 2 : ℕ))).mpr
    push_cast at hprod ⊢
    nlinarith
  have hr := Real.sqrt_le_sqrt hrat
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * S)] at hr
  nlinarith

end PESS.DenseAlgorithmParameters
