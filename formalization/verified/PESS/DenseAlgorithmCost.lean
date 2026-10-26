module
public import PESS.DenseAlgorithmBinPhysical
public import PESS.DenseAlgorithmParameters
public import PESS.PrimeHashCost
public import PESS.CountingCost

@[expose] public section

/-!
# Polynomial bounds on the actual dense-bin traces

The parameter estimates in this file apply before conditioning on any
successful hash, sample, or search. The left sides count the instrumented
procedures and their actual iteration tickets. They are word/decoder macro
counts; a bit-circuit refinement must multiply by the costs of those macros.
-/

namespace PESS.DenseAlgorithmCost

open PESS.DenseAlgorithmBinPhysical PESS.DenseAlgorithmBinTrace
open PESS.DenseAlgorithmParameters PESS.DenseAlgorithmMixture PESS.PrimeHashList
open PESS.DenseAlgorithmSampleExecution

theorem generated_log_le (S L ell : ℕ) (hS : 0 < S) (hSpow : S ≤ 2 ^ ell) :
    (2 * sampleSize (listExponent (S * L))).log2 + 2 ≤ 2 * width ell L := by
  rw [sampleSize_power_two]
  have heq : 2 * 2 ^ (rangeExponent (listExponent (S * L)) + 10) =
      2 ^ (rangeExponent (listExponent (S * L)) + 11) := by
    rw [show rangeExponent (listExponent (S * L)) + 11 =
      (rangeExponent (listExponent (S * L)) + 10) + 1 by omega, pow_succ]
    ring
  rw [heq, Nat.log2_two_pow]
  have hj := prime_exponent_le S L ell hS hSpow
  have hs := size_le_self (listExponent (S * L) + 1)
  unfold rangeExponent width
  omega

theorem stepBudget_le (w cap W : ℕ) (hw : w ≤ W) (hc : cap ≤ 8 * W) (hW : 20 ≤ W) :
    stepBudget w cap ≤ 64 * W ^ 2 := by
  have hm : cap * (2 * w + 5) ≤ (8 * W) * (2 * W + 5) := by gcongr
  unfold stepBudget
  nlinarith

theorem binBudget_polynomial (w k Q W S : ℕ) (T : ℝ)
    (hW : 20 ≤ W) (hS : 1 ≤ S) (hw : w ≤ W)
    (hk : k ≤ 65536 * S * W ^ 2)
    (hc : PESS.DenseAlgorithmRejection.rejectionCap k ≤ 8 * W)
    (hl : (2 * k).log2 + 2 ≤ 2 * W)
    (hQ : (Q : ℝ) ≤ 24 * T + 4) (hT : 0 ≤ T) :
    (binBudget w k Q : ℝ) ≤ 16777216 * (W : ℝ) ^ 4 * (S + T) := by
  have hs := stepBudget_le w _ W hw hc hW
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 * W ≤ W ^ 2 := by nlinarith
  have hp : 1 ≤ S * W ^ 4 := by simpa using Nat.mul_le_mul hS (Nat.one_le_pow 4 W hW1)
  have hsam : k * stepBudget w (PESS.DenseAlgorithmRejection.rejectionCap k) ≤
      4194304 * S * W ^ 4 := by
    calc
      _ ≤ (65536 * S * W ^ 2) * (64 * W ^ 2) := Nat.mul_le_mul hk hs
      _ = _ := by ring
  have hsort : 26 * ((2 * k).log2 + 1) * k ≤ 1703936 * S * W ^ 4 := by
    calc
      _ ≤ 26 * (W ^ 2) * (65536 * S * W ^ 2) := by gcongr; omega
      _ = _ := by ring
  have hclass : k * stepBudget w (PESS.DenseAlgorithmRejection.rejectionCap k) + 1 +
      26 * ((2 * k).log2 + 1) * k ≤ 5898241 * S * W ^ 4 := by nlinarith only [hsam, hsort, hp]
  have hw4 : W ≤ W ^ 4 := by
    have hw2 : W ≤ W ^ 2 := by nlinarith
    have hsquare : W ^ 2 ≤ W ^ 4 := by
      calc
        _ = 1 * W ^ 2 := by ring
        _ ≤ W ^ 2 * W ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 W hW1)
        _ = _ := by ring
    exact hw2.trans hsquare
  have hw4r : (W : ℝ) ≤ W ^ 4 := by exact_mod_cast hw4
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hlr : (((2 * k).log2 + 2 : ℕ) : ℝ) ≤ 2 * W := by exact_mod_cast hl
  have hquant : (((2 * Q + 1) * ((2 * k).log2 + 2) : ℕ) : ℝ) ≤
      96 * (W : ℝ) ^ 4 * T + 18 * S * (W : ℝ) ^ 4 := by
    have hleft : (2 * Q + 1 : ℕ) ≤ (48 * T + 9 : ℝ) := by
      push_cast
      linarith
    have hprod := mul_le_mul hleft hlr (by positivity : (0 : ℝ) ≤ ((2 * k).log2 + 2 : ℕ))
      (by positivity : (0 : ℝ) ≤ 48 * T + 9)
    have hwt := mul_le_mul_of_nonneg_right hw4r hT
    have hsw := mul_le_mul_of_nonneg_right hSr (by positivity : (0 : ℝ) ≤ W ^ 4)
    push_cast at hprod ⊢
    nlinarith
  have hclassr : ((k * stepBudget w (PESS.DenseAlgorithmRejection.rejectionCap k) + 1 +
      26 * ((2 * k).log2 + 1) * k : ℕ) : ℝ) ≤ 5898241 * S * (W : ℝ) ^ 4 := by
    exact_mod_cast hclass
  unfold binBudget
  rw [Nat.cast_add]
  have hst : 0 ≤ (S : ℝ) * (W : ℝ) ^ 4 := by positivity
  have htt : 0 ≤ (W : ℝ) ^ 4 * T := mul_nonneg (by positivity) hT
  nlinarith

set_option maxHeartbeats 1200000 in
/-- The complete executed bin trace has the advertised excess-sensitive form. -/
theorem generated_binTrace_bound (S L ell M Δ w b : ℕ)
    (hS : 0 < S) (hL : 0 < L) (hSM : S ≤ M) (hSpow : S ≤ 2 ^ ell)
    (hΔ : 0 < Δ) (hw : w ≤ width ell L) (hb : b ≤ 2 ^ w)
    (key : Rank w → ℤ)
    (tape : PESS.DenseAlgorithmTape.Tape
      (PESS.DenseAlgorithmTape.Tape (Rank w)
        (PESS.DenseAlgorithmRejection.rejectionCap (sampleSize (listExponent (S * L)))))
      (sampleSize (listExponent (S * L))))
    (ticket : Fin (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M)) :
    (traceCount (binTrace key b hb (sampleSize (listExponent (S * L)))
      (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M) tape ticket) : ℝ) ≤
      16777216 * (width ell L : ℝ) ^ 4 * (S + (M : ℝ) / (S * Real.sqrt Δ)) := by
  have ht := binTrace_bound (w := w) key b hb (sampleSize (listExponent (S * L)))
    (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M) tape ticket
  have htr : (traceCount (binTrace key b hb (sampleSize (listExponent (S * L)))
      (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M) tape ticket) : ℝ) ≤
      (binBudget w (sampleSize (listExponent (S * L)))
        (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M) : ℝ) := by
    exact_mod_cast ht
  apply htr.trans
  exact binBudget_polynomial _ _ _ _ _ _ (by unfold width; omega) hS hw
    (generated_samples_le S L ell hS hL hSpow)
    (generated_rejectionCap_le S L ell hS hSpow)
    (generated_log_le S L ell hS hSpow)
    (by convert binCap_upper M S Δ hS hSM hΔ using 1 <;> ring) (by positivity)

end PESS.DenseAlgorithmCost
