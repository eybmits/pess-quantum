module

public import PESS.NativeNumericSource
public import PESS.NativeZeroReflection
public import PESS.NumericSamplerResources

@[expose] public section

/-!
# Native gate ledger for the complete numerical sampling stage

The ledger expands the source and inverse-source calls in the actual
amplification word. Arithmetic entries inspect the emitted native circuit;
rotation entries inspect the literal angle words; reflections inspect the
native compute/phase/uncompute circuit. Phase estimation and fair-bit
generation are included. Compact witness searches have a separate ledger.
-/

namespace PESS.NativeSamplerCost

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open scoped BigOperators
open QuantumPreparation QuantumSourceCircuit QuantumPaddedExecution QuantumExcessExecution
open QuantumAngleEncoding QuantumUniformSolver
open NumericSamplerResources MainResourceBounds StabilityProfile StabilityFourier
open StabilityDispatch StabilityBranchBudget

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

noncomputable def preparationEvents (p B : ℕ) : ℕ :=
  indexBits q +
    4 * (NativeLoaderExecution.circuit p B (sourceDimension q) false d a).eventCost.card +
    2 * (NativeLoaderExecution.circuit p B (sourceDimension q) true d a).eventCost.card +
    (angleCode p false).length + (angleCode p true).length + (angleCode p false).length

theorem preparationEvents_eq (p B : ℕ) :
    preparationEvents d a p B = indexBits q +
      4 * (NativeLoaderExecution.circuit p B (sourceDimension q) false d a).eventCost.card +
      2 * (NativeLoaderExecution.circuit p B (sourceDimension q) true d a).eventCost.card +
      24 * p + 123 := by
  simp only [preparationEvents, angleCode_length]
  omega

noncomputable def zeroEvents (q : ℕ) : ℕ :=
  (NativeZeroReflection.circuit (indexBits q)).eventCost.card

noncomputable def instructionEvents (p B : ℕ) : Instruction → ℕ
  | .prepare | .inversePrepare => preparationEvents d a p B
  | .zeroPhase => zeroEvents q
  | .markPhase => 1

noncomputable def amplificationEvents (p B j : ℕ) : ℕ :=
  ((amplificationCode j).map (instructionEvents d a p B)).sum

theorem amplificationEvents_eq (p B j : ℕ) :
    amplificationEvents d a p B j =
      (2 * j + 1) * preparationEvents d a p B + j * (zeroEvents q + 1) := by
  induction j with
  | zero => simp [amplificationEvents, amplificationCode, instructionEvents]
  | succ j ih =>
      simp only [amplificationEvents, amplificationCode, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, instructionEvents,
        Nat.add_zero] at *
      nlinarith only [ih]

/-- The measured phase circuit plus measurement and fair-bit generation.
Only upper bounds on the small classical measurement counters are used. -/
noncomputable def measurementEvents (p : ℕ) : ℕ :=
  phaseGateCount q (timeBits q) (timeBits_valid q) + 2 * timeBits q + indexBits q + 2 * p + 2

noncomputable def attemptEvents (B j : ℕ) : ℕ :=
  amplificationEvents d a (QuantumNumericSampler.precision B) B j +
    measurementEvents (q := q) (QuantumNumericSampler.precision B)

noncomputable def attemptCap (B : ℕ) : ℕ :=
  2 * naturalIterationCap B * preparationEvents d a (QuantumNumericSampler.precision B) B +
    naturalIterationCap B * (zeroEvents q + 1) +
    measurementEvents (q := q) (QuantumNumericSampler.precision B)

theorem attemptEvents_le (B j : ℕ) (hj : j < naturalIterationCap B) :
    attemptEvents d a B j ≤ attemptCap d a B := by
  have h₁ := Nat.mul_le_mul_right (preparationEvents d a (QuantumNumericSampler.precision B) B)
    (show 2 * j + 1 ≤ 2 * naturalIterationCap B by omega)
  have h₂ := Nat.mul_le_mul_right (zeroEvents q + 1) hj.le
  rw [attemptEvents, amplificationEvents_eq, attemptCap]
  omega

noncomputable def scheduleEvents (Delta : ℕ) : ℕ :=
  ((guessSchedule Delta).map (fun B => 1024 * attemptCap d a B)).sum

/-- The finite-control ledger is bounded by the actual source-call budget
once every generated scale has one common native cost bound. -/
theorem scheduleEvents_bound (Delta K : ℕ)
    (hsource : ∀B ∈ guessSchedule Delta,
      preparationEvents d a (QuantumNumericSampler.precision B) B ≤ K)
    (hfixed : ∀B ∈ guessSchedule Delta,
      zeroEvents q + 1 + measurementEvents (q := q) (QuantumNumericSampler.precision B) ≤ K) :
    scheduleEvents d a Delta ≤ 2 * sourceCallBudget Delta * K := by
  have hcap (B : ℕ) (hB : B ∈ guessSchedule Delta) :
      attemptCap d a B ≤ 4 * naturalIterationCap B * K := by
    have hp := hsource B hB
    have hf := hfixed B hB
    have hpos : 1 ≤ naturalIterationCap B := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul_left (2 * naturalIterationCap B) hp
    have hfix := Nat.mul_le_mul_left (naturalIterationCap B) hf
    have hmeasure := Nat.mul_le_mul_right
      (measurementEvents (q := q) (QuantumNumericSampler.precision B)) hpos
    unfold attemptCap
    nlinarith
  have hsum (bs : List ℕ)
      (hc : ∀B ∈ bs, attemptCap d a B ≤ 4 * naturalIterationCap B * K) :
      (bs.map (fun B => 1024 * attemptCap d a B)).sum ≤
        2 * (bs.map (fun B => 1024 * (2 * naturalIterationCap B))).sum * K := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
        have hb := hc B (by simp)
        have ht := ih (fun C hC => hc C (by simp [hC]))
        simp only [List.map_cons, List.sum_cons] at *
        nlinarith
  exact hsum _ hcap

/-- A deliberately loose polynomial; constants are kept explicit rather
than hidden in an unproved asymptotic annotation. -/
def inputPolynomial (I : ℕ) : ℕ := 10 ^ 24 * 12 ^ 15 * (I + 30) ^ 15

private theorem preparation_count_bound (r p x y J : ℕ)
    (hx : x ≤ 10 ^ 18 * 12 ^ 15 * J)
    (hy : y ≤ 10 ^ 18 * 12 ^ 15 * J)
    (hr : r + 24 * p + 123 ≤ 30 * J) :
    r + 4 * x + 2 * y + 24 * p + 123 ≤ 10 ^ 24 * 12 ^ 15 * J := by
  omega

private theorem fixed_count_bound (z t r p phase J : ℕ)
    (hf : z + 1 + 2 * t + r + 2 * p + 2 ≤ 130 * J)
    (hp : phase ≤ 48072 * J) :
    z + 1 + (phase + 2 * t + r + 2 * p + 2) ≤ 10 ^ 24 * 12 ^ 15 * J := by
  omega

attribute [local irreducible] NativeLoaderExecution.circuit NativeZeroReflection.circuit
  NumericSamplerResources.phaseGateCount

theorem localCosts_of_bounds (p B I : ℕ)
    (halpha : (NativeLoaderExecution.circuit p B (sourceDimension q) false d a).eventCost.card ≤
      10 ^ 18 * 12 ^ 15 * (I + 30) ^ 15)
    (hbeta : (NativeLoaderExecution.circuit p B (sourceDimension q) true d a).eventCost.card ≤
      10 ^ 18 * 12 ^ 15 * (I + 30) ^ 15)
    (hp : p ≤ I + 27) (hr : indexBits q ≤ I + 5)
    (ht : timeBits q ≤ 2 * I + 11)
    (hf : phaseGateCount q (timeBits q) (timeBits_valid q) ≤ 6009 * (2 * I + 12) ^ 3) :
    preparationEvents d a p B ≤ inputPolynomial I ∧
      zeroEvents q + 1 + measurementEvents (q := q) p ≤ inputPolynomial I := by
  let J := I + 30
  have hJ : 1 ≤ J := by unfold J; omega
  have hJ15 : J ≤ J ^ 15 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 15 by decide)
  have hJ315 : J ^ 3 ≤ J ^ 15 := Nat.pow_le_pow_right hJ (by decide)
  have hz := NativeZeroReflection.circuit_event_bound (indexBits q)
  change zeroEvents q ≤ 120 * (indexBits q + 1) + 29 at hz
  have hphase : phaseGateCount q (timeBits q) (timeBits_valid q) ≤ 48072 * J ^ 15 := by
    calc
      _ ≤ 6009 * (2 * I + 12) ^ 3 := hf
      _ ≤ 6009 * (2 * J) ^ 3 := by gcongr; unfold J; omega
      _ = 48072 * J ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hJ315
  have hrest : indexBits q + 24 * p + 123 ≤ 30 * J := by unfold J; omega
  have hrest' := hrest.trans (Nat.mul_le_mul_left 30 hJ15)
  constructor
  · exact (preparationEvents_eq d a p B).le.trans
      (preparation_count_bound _ _ _ _ _ halpha hbeta hrest')
  · have hfixed : zeroEvents q + 1 + 2 * timeBits q + indexBits q + 2 * p + 2 ≤ 130 * J := by
      unfold J
      omega
    have hfixed' := hfixed.trans (Nat.mul_le_mul_left 130 hJ15)
    exact fixed_count_bound _ _ _ _ _ _ hfixed' hphase

/- Keep source-program dimensions symbolic when specializing the dependent
native-circuit bound to the kernel description. -/
attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus
  NativeLoaderExecution.builder RawLoaderProgram.alpha RawLoaderProgram.beta RawCoefficientProgram.padded

theorem kernel_localCosts (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    preparationEvents D.radix weights (QuantumNumericSampler.precision B) B ≤ inputPolynomial (inputBits d a) ∧
    zeroEvents q + 1 + measurementEvents (q := q) (QuantumNumericSampler.precision B) ≤
      inputPolynomial (inputBits d a) := by
  dsimp only
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have hr : indexBits q ≤ inputBits d a + 5 := by
    have hb := indexBits_le q (digitBits d + 5)
      (IntegerAlgorithm.kernelModulus_pos d a hd ha hpess) (kernel_modulus_power d a hd ha hpess)
    exact hb.trans (Nat.add_le_add_right (digitBits_le_inputBits d a) 5)
  exact localCosts_of_bounds D.radix weights (QuantumNumericSampler.precision B) B (inputBits d a)
    (kernel_native_resources d a hd ha hpess S B hS hB weights false).1
    (kernel_native_resources d a hd ha hpess S B hS hB weights true).1
    (kernel_precision d a hd ha hpess S B hS hB) hr
    (kernel_timeBits d a hd ha hpess) (kernel_phaseGateCount d a hd ha hpess)

/-- All guesses and all 1024 repetitions of the native numeric sampler,
including the native measurement and both reflections, obey the integer
branch's target scale. Compact witness-query gates are counted separately. -/
theorem kernel_scheduleEvents (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hSM : S < kernelPopulation d a hd ha hpess)
    (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : visible d a * S ≤ H * boxPopulation d)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (scheduleEvents D.radix weights (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) : ℝ) ≤
      (2 * 839385088 * 10 ^ 24 * 12 ^ 15 : ℝ) * (inputBits d a + 30 : ℕ) ^ 16 *
        (Real.sqrt (boxPopulation d) / S) := by
  dsimp only
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let Delta := ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S
  have hs := scheduleEvents_bound D.radix weights Delta (inputPolynomial (inputBits d a))
    (fun B hB => (kernel_localCosts d a hd ha hpess S B hS hB weights).1)
    (fun B hB => (kernel_localCosts d a hd ha hpess S B hS hB weights).2)
  have hc := kernel_sourceCallBudget d a hd ha hpess S hS hSM hquarter hbranch
  have hsr : (scheduleEvents D.radix weights Delta : ℝ) ≤
      2 * (sourceCallBudget Delta : ℝ) * inputPolynomial (inputBits d a) := by exact_mod_cast hs
  apply hsr.trans
  calc
    _ ≤ 2 * (839385088 * (inputBits d a + 30 : ℕ) * (Real.sqrt (boxPopulation d) / S)) *
        (inputPolynomial (inputBits d a) : ℝ) := by
      gcongr
      exact hc.trans (by gcongr <;> norm_num)
    _ = _ := by
      simp only [inputPolynomial, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

end PESS.NativeSamplerCost
