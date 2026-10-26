module

public import PESS.QuantumNumericLoader
public import PESS.FourierBounds

@[expose] public section

/-!
# The finite-arithmetic padded Fourier source and its actual amplification word

The numerical source evaluates the factorized coefficient, performs rational
clipping, computes square roots and arctangents by proved finite routines,
rounds the angles to a dyadic grid, and executes three rotations. The error
is proved against the original source for a correct excess scale. Every
other scale still defines a unitary preparation and inverse.
-/

namespace PESS.QuantumNumericSource

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumSourceCircuit
open QuantumPaddedExecution QuantumExcessExecution QuantumApproximateExecution

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

/-- The padded coefficient computation has a literal rational safety certificate. -/
theorem padded_rational_bound (p B : ℕ) (j : Fin (sourceDimension q)) :
    NumericClipping.normSquare (NumericClipping.padded p B d a j) ≤ 4 / 9 := by
  have h := NumericClipping.padded_bound p B d a j
  have hr : (NumericClipping.normSquare (NumericClipping.padded p B d a j) : ℝ) ≤ 4 / 9 := by
    rw [NumericClipping.normSquare_value, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (RationalComplex.value (NumericClipping.padded p B d a j))]
  have hq := (Rat.cast_le (K := ℝ)).mp (show
      (NumericClipping.normSquare (NumericClipping.padded p B d a j) : ℝ) ≤ ((4 / 9 : ℚ) : ℝ) by
        norm_num
        exact hr)
  exact hq

/-- The input promise and an upper excess guess imply the actual coefficient guard. -/
theorem coefficient_bound (B : ℕ) (hB : 0 < B)
    (hqX : q ≤ Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B)
    (k : ZMod q) :
    ‖FourierEvaluation.coefficient d a k / (4 * B : ℕ)‖ ≤ 1 / 2 := by
  have h := FourierBounds.scaled_coefficient_bound (ExcessFourier.boxSum d a) hqX
    (B := (B : ℝ)) (by exact_mod_cast hB) (by exact_mod_cast hFB) k
  simpa only [FourierEvaluation.coefficient_correct, Nat.cast_mul, Nat.cast_ofNat,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using h

/-- Numeric padding and exact padding agree to the proved coefficient precision. -/
theorem padded_error (p B : ℕ) (hp : 3 ≤ p) (hB : 0 < B)
    (hqX : q ≤ Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B)
    (j : Fin (sourceDimension q)) :
    ‖RationalComplex.value (NumericClipping.padded p B d a j) -
      sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B j‖ ≤
      (1 / 2 : ℝ) ^ p := by
  rw [← boxCoefficients_correct]
  unfold boxCoefficients NumericClipping.padded pad
  by_cases hj : j.val < q
  · simp only [hj, ↓reduceIte]
    have hb := coefficient_bound d a B hB hqX hFB (j.val : ZMod q)
    have hc : Complex.normSq (FourierEvaluation.coefficient d a (j.val : ZMod q) /
        (4 * (B : ℝ) : ℂ)) ≤ 1 / 4 := by
      rw [Complex.normSq_eq_norm_sq]
      have he : (4 * (B : ℝ) : ℂ) = ((4 * B : ℕ) : ℂ) := by push_cast; rfl
      rw [he]
      nlinarith [norm_nonneg (FourierEvaluation.coefficient d a (j.val : ZMod q) / (4 * B : ℕ))]
    rw [QuantumExcessExecution.clip_eq _ hc]
    have h := NumericClipping.amplitude_error p B hp hB d a (j.val : ZMod q) hb
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat] using h
  · simp only [hj, ↓reduceIte, RationalComplex.value_zero, sub_zero, norm_zero]
    positivity

/-- All exact radially clipped coefficients lie in the numerical comparison disk. -/
theorem exact_padded_bound (B : ℕ) (j : Fin (sourceDimension q)) :
    ‖sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B j‖ ≤ 3 / 4 := by
  have h := source_coefficient_bound (R := sourceDimension q)
    (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) (B : ℝ) j
  change Complex.normSq (sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B j) ≤ _ at h
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B j)]

/-- Hadamards followed by the actual finite-arithmetic, dyadic-angle loading word. -/
noncomputable def preparation (p B : ℕ) : Unitary (Fin (sourceDimension q) × Bool) :=
  Unitary.comp (QuantumHadamard.liftLeft (indexUniform q))
    (QuantumNumericLoader.unitary p (NumericClipping.padded p B d a))

/-- The complete preparation error contains no uninstantiated numerical oracle hypothesis. -/
theorem preparation_error (p B : ℕ) (hp : 3 ≤ p) (hB : 0 < B)
    (hqX : q ≤ Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B)
    (v : State (Fin (sourceDimension q) × Bool)) :
    ‖vector (preparation d a p B v -
      sourcePreparation (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B v)‖ ≤
      37 * (1 / 2 : ℝ) ^ p * ‖vector v‖ := by
  have h := QuantumNumericLoader.unitary_coefficient_error p
    (sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B)
    (NumericClipping.padded p B d a) (exact_padded_bound d a B)
    (padded_rational_bound d a p B) (padded_error d a p B hp hB hqX hFB)
    (QuantumHadamard.liftLeft (indexUniform q) v)
  rw [unitary_norm] at h
  exact h

/-- Error after the very same capped-amplification instruction word used by the exact proof. -/
theorem amplified_error (p B j : ℕ) (hp : 3 ≤ p) (hB : 0 < B)
    (hqX : q ≤ Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B) :
    ‖vector (execute (preparation d a p B) (0, false) paddedFlag
        (amplificationCode j) (ket (0, false)) -
      run (source (R := sourceDimension q)
        (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B) paddedFlag j)‖ ≤
      (4 * j + 1) * (37 * (1 / 2 : ℝ) ^ p) := by
  have h := amplification_error (preparation d a p B)
    (sourcePreparation (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B)
    (0, false) paddedFlag (37 * (1 / 2 : ℝ) ^ p) (by positivity)
    (preparation_error d a p B hp hB hqX hFB) j
  rw [source_amplification_executes] at h
  exact h

end PESS.QuantumNumericSource
