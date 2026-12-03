module

public import PESS.QuantumNumericSource
public import PESS.QuantumMeasurementError

@[expose] public section

/-!
# Finite-precision excess sampling with no numerical oracle

The precision is a natural expression in the supplied excess guess. The
source is obtained from the actual rational coefficient and angle programs;
its reflection uses the actual preparation and inverse. Measured output
uses the native modular-shift and binary-QFT word. Correctness and a constant
success probability follow for the fully instantiated numerical process.
-/

namespace PESS.QuantumNumericSampler

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumSourceCircuit
open QuantumPaddedExecution QuantumExcessExecution QuantumApproximateExecution
open QuantumPhaseBounds QuantumMeasurementError

/-- Sixteen guard bits beyond the fair-bit iteration register. -/
def precision (B : ℕ) : ℕ := Nat.log2 (16 * (Nat.sqrt B + 1)) + 16

theorem precision_ge_three (B : ℕ) : 3 ≤ precision B := by unfold precision; omega

/-- The chosen precision is explicitly sufficient for every capped iteration. -/
theorem precision_error_budget (B : ℕ) :
    296 * (naturalIterationCap B : ℝ) * (1 / 2 : ℝ) ^ precision B ≤ 1 / 32 := by
  unfold naturalIterationCap precision
  simp only [Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have hp (k : ℕ) : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = 296 * ((2 : ℝ) ^ Nat.log2 (16 * (Nat.sqrt B + 1)) *
        (1 / 2 : ℝ) ^ Nat.log2 (16 * (Nat.sqrt B + 1))) * (1 / 2 : ℝ) ^ 16 := by ring
    _ ≤ 1 / 32 := by rw [hp]; norm_num

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

noncomputable def amplified (B j : ℕ) : State (Fin (sourceDimension q) × Bool) :=
  execute (QuantumNumericSource.preparation d a (precision B) B) (0, false) paddedFlag
    (amplificationCode j) (ket (0, false))

theorem amplified_mass (B j : ℕ) : mass (amplified d a B j) = 1 := by
  rw [amplified, execute_mass, ket_mass]

noncomputable def frequency (B j : ℕ) : State (ZMod q) :=
  extract (sourceDimension_bounds q).1 (amplified d a B j)

theorem frequency_mass_le_one (B j : ℕ) : mass (frequency d a B j) ≤ 1 := by
  exact (extract_mass (sourceDimension_bounds q).1 (amplified d a B j)).trans_eq (amplified_mass d a B j)

/-- Actual native phase-estimation output, averaged using exactly the cap's fair bits. -/
noncomputable def residueWeight (B : ℕ) (r : ZMod q) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    QuantumMeasuredCollision.nativeMeasuredWeight (frequency d a B j) r) / naturalIterationCap B

theorem residueWeight_nonneg (B : ℕ) (r : ZMod q) : 0 ≤ residueWeight d a B r := by
  unfold residueWeight
  simp_rw [QuantumMeasuredCollision.nativeMeasuredWeight_refines]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => decodedWeight_nonneg _ _)) (Nat.cast_nonneg _)

theorem residueWeight_sum_le_one (B : ℕ) : (∑ r, residueWeight d a B r) ≤ 1 := by
  have hL : (0 : ℝ) < naturalIterationCap B := by unfold naturalIterationCap; positivity
  unfold residueWeight
  simp_rw [QuantumMeasuredCollision.nativeMeasuredWeight_refines]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [decodedWeight_sum]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ ∑ _j ∈ Finset.range (naturalIterationCap B), (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => frequency_mass_le_one d a B j)
    _ = _ := by simp

noncomputable def sampledCollision (B : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    decodedEvent (M := QuantumMeasuredCollision.timeDimension q)
      (isCollision (ExcessFourier.boxSum d a)) (frequency d a B j)) / naturalIterationCap B

theorem residueWeight_collision (B : ℕ) :
    (∑ r, if isCollision (ExcessFourier.boxSum d a) r then residueWeight d a B r else 0) =
      sampledCollision d a B := by
  unfold residueWeight sampledCollision decodedEvent
  simp_rw [QuantumMeasuredCollision.nativeMeasuredWeight_refines]
  have hite (r : ZMod q) :
      (if isCollision (ExcessFourier.boxSum d a) r = true then
        (∑ j ∈ Finset.range (naturalIterationCap B),
          decodedWeight (M := QuantumMeasuredCollision.timeDimension q) (frequency d a B j) r) /
            naturalIterationCap B else 0) =
      (∑ j ∈ Finset.range (naturalIterationCap B),
        if isCollision (ExcessFourier.boxSum d a) r = true then
          decodedWeight (M := QuantumMeasuredCollision.timeDimension q) (frequency d a B j) r else 0) /
            naturalIterationCap B := by cases isCollision (ExcessFourier.boxSum d a) r <;> simp
  simp_rw [hite]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- A pointwise loss bound includes source arithmetic, amplification, padding, and native measurement. -/
theorem event_error (B j : ℕ) (hB : 0 < B) (hj : j < naturalIterationCap B)
    (hqX : q ≤ Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B) :
    |decodedEvent (M := QuantumMeasuredCollision.timeDimension q)
      (isCollision (ExcessFourier.boxSum d a)) (frequency d a B j) -
      decodedEvent (M := QuantumMeasuredCollision.timeDimension q)
      (isCollision (ExcessFourier.boxSum d a))
      (QuantumMeasuredCollision.frequencyState (ExcessFourier.boxSum d a) B j)| ≤ 1 / 32 := by
  let old := run (QuantumCollisionCorrectness.paddedSamplerSource (ExcessFourier.boxSum d a) B) paddedFlag j
  have hold : mass old = 1 := run_mass_normalized _ _ (source_mass _ _) _
  have he := extractedEvent_error (sourceDimension_bounds q).1
    (indexBits (2 * q ^ 2)) (isCollision (ExcessFourier.boxSum d a))
    (amplified d a B j) old (by rw [amplified_mass]) hold.le
  have ha := QuantumNumericSource.amplified_error d a (precision B) B j
    (precision_ge_three B) hB hqX hFB
  change ‖vector (amplified d a B j - old)‖ ≤ _ at ha
  have hjr : (4 * j + 1 : ℝ) ≤ 4 * naturalIterationCap B := by exact_mod_cast (by omega : 4 * j + 1 ≤ 4 * naturalIterationCap B)
  have herr : 2 * ‖vector (amplified d a B j - old)‖ ≤
      296 * naturalIterationCap B * (1 / 2 : ℝ) ^ precision B := by
    have hm := mul_le_mul_of_nonneg_right hjr (show 0 ≤ (37 : ℝ) * (1 / 2 : ℝ) ^ precision B by positivity)
    nlinarith
  have ht := he.trans (herr.trans (precision_error_budget B))
  have heq : extract (sourceDimension_bounds q).1 old =
      QuantumMeasuredCollision.frequencyState (ExcessFourier.boxSum d a) B j := rfl
  rw [heq] at ht
  simpa only [← QuantumMeasuredCollision.timeDimension_power_two, frequency] using ht

/-- Constant collision sampling for the complete numerical implementation. -/
theorem sampledCollision_success (B : ℕ) (hB : 0 < B)
    (hqX : q < Fintype.card (∀ i : Fin m, Fin (d i)))
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a)) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity (ExcessFourier.boxSum d a))) :
    (1 : ℝ) / 32 ≤ sampledCollision d a B := by
  have hL : (0 : ℝ) < naturalIterationCap B := by unfold naturalIterationCap; positivity
  have hpadded : (1 : ℝ) / 8 ≤
      QuantumCollisionCorrectness.paddedSamplerCollisionProbability (ExcessFourier.boxSum d a) B :=
    (padded_sampler_collision (sourceDimension_bounds q).1 (sourceDimension_bounds q).2.le
      (ExcessFourier.boxSum d a) B hqX.le
      (IdealSampler.excess_pos_of_pigeonhole _ hqX) hB hFB hBF).2.2
  have hideal : (1 : ℝ) / 16 ≤ QuantumMeasuredCollision.sampledCollision (ExcessFourier.boxSum d a) B := by
    linarith [QuantumMeasuredCollision.sampledCollision_lower (ExcessFourier.boxSum d a) B]
  have hpoint (j : ℕ) (hj : j ∈ Finset.range (naturalIterationCap B)) :
      decodedEvent (M := QuantumMeasuredCollision.timeDimension q) (isCollision (ExcessFourier.boxSum d a))
        (QuantumMeasuredCollision.frequencyState (ExcessFourier.boxSum d a) B j) ≤
      decodedEvent (M := QuantumMeasuredCollision.timeDimension q) (isCollision (ExcessFourier.boxSum d a))
        (frequency d a B j) + 1 / 32 := by
    have h := (abs_le.mp (event_error d a B j hB (Finset.mem_range.mp hj) hqX.le hFB)).1
    linarith
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hd := div_le_div_of_nonneg_right hs hL.le
  rw [add_div, mul_div_cancel_left₀ _ hL.ne'] at hd
  change QuantumMeasuredCollision.sampledCollision (ExcessFourier.boxSum d a) B ≤
    sampledCollision d a B + 1 / 32 at hd
  linarith

end PESS.QuantumNumericSampler
