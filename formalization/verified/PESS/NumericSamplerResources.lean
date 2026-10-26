module

public import PESS.BinaryResourceBounds
public import PESS.RawCoefficientCost
public import PESS.LoaderWidthBound
public import PESS.NativeLoaderResources
public import PESS.QuantumNativeMeasurement

@[expose] public section

/-!
# Resources of every actual numerical sampler guess

The precision, source-call counts, raw coefficient/angle programs, phase
measurement gates, and explicit registers below are derived from literal
programs. Every bound holds for wrong guesses as well as the correct scale.
The raw arithmetic operations are not assigned unit primitive-gate cost;
the separate fixed-word compiler supplies that refinement.
-/

namespace PESS.NumericSamplerResources

open scoped BigOperators
open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering
open PESS.StabilityReductions PESS.StabilityDispatch PESS.StabilityBranchBudget
open PESS.MainResourceBounds PESS.CoreResourceExecution
open PESS.QuantumPreparation PESS.QuantumUniformSolver PESS.QuantumExcessExecution

/-- Every ticket in the actual dyadic list is positive and at most twice its
supplied population threshold. -/
theorem guess_bounds (Delta B : ℕ) (hD : 0 < Delta) (hB : B ∈ guessSchedule Delta) :
    0 < B ∧ B ≤ 2 * Delta := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
  have hi' := List.mem_range.mp hi
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ Nat.log2 Delta + 1 by omega)
  have hd := Nat.log2_self_le hD.ne'
  constructor
  · positivity
  · rw [pow_succ] at hp
    omega

theorem threshold_le_population (M S : ℕ) (hS : 1 ≤ S) :
    PESS.ModularBoxSchedule.threshold M S ≤ M := by
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < S)).mpr
  nlinarith

/-- A value bound, rather than an oracle promise about precision, controls
the literal `log2(16*(sqrt B+1))+16` choice. -/
theorem precision_of_power_bound (B L : ℕ) (hB : B ≤ 2 ^ L) :
    PESS.QuantumNumericSampler.precision B ≤ L + 21 := by
  have hr := Nat.sqrt_le_self B
  have hp : 0 < 2 ^ L := by positivity
  have h : 16 * (Nat.sqrt B + 1) ≤ 2 ^ (L + 5) := by
    rw [pow_add]
    norm_num
    omega
  have hl := log2_le_of_le_power _ _ h
  unfold PESS.QuantumNumericSampler.precision
  omega

theorem indexBits_le (q L : ℕ) (hq : 0 < q) (h : q ≤ 2 ^ L) :
    PESS.QuantumSourceCircuit.indexBits q ≤ L := by
  unfold PESS.QuantumSourceCircuit.indexBits
  split_ifs with hone
  · omega
  · have hz : q - 1 ≠ 0 := by omega
    have hl := (Nat.log2_lt hz).mpr (show q - 1 < 2 ^ L by omega)
    omega

variable {m : ℕ}

/-- Sum of the actual geometric doubling depths is controlled by the
population logarithm plus the number of digit coordinates. -/
theorem roundsTotal_le (d : Fin m → ℕ) (hd : ∀i, 0 < d i) :
    PESS.RawCoefficientCost.roundsTotal d ≤ Nat.log2 (boxPopulation d) + m := by
  have hpow : 2 ^ (∑ i, (d i).log2) ≤ boxPopulation d := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => Nat.log2_self_le (hd i).ne')
  have hN : boxPopulation d ≠ 0 := (population_positive d hd).ne'
  have hl := (Nat.le_log2 hN).mpr hpow
  rw [PESS.RawCoefficientCost.roundsTotal_eq d hd, Finset.sum_add_distrib]
  simpa using Nat.add_le_add_right hl m

private theorem description_kernel_dimension (d a : Fin m → ℕ) (hd : ∀i, 1 ≤ d i)
    (k : PESS.KernelConstruction.Data d a) (hk : PESS.KernelConstruction.Valid d a k) :
    (PESS.CoreProductEncoding.kernelDescription d a hd k hk).dimension = m := by
  rcases k with ⟨shape, q, recover⟩
  cases shape <;> rfl

theorem kernel_dimension (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension = m :=
  description_kernel_dimension _ _ _ _ _

/-- Every guess executed on the constructed kernel fits in six additional
bits beyond the original digit-encoding population bound. -/
theorem kernel_guess_power (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) :
    B ≤ 2 ^ (digitBits d + 6) := by
  have hM : 0 < kernelPopulation d a hd ha hpess := by
    have h := PESS.IntegerAlgorithm.kernelModulus_lt d a hd ha hpess
    have hq := PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess
    change _ < kernelPopulation d a hd ha hpess at h
    omega
  have hD := PESS.ModularBoxSchedule.threshold_pos (kernelPopulation d a hd ha hpess) S hM (by omega : 0 < S)
  have hb := (guess_bounds _ _ hD hB).2
  have hc := threshold_le_population (kernelPopulation d a hd ha hpess) S hS
  have hm := kernelPopulation_lt_original_scale d a hd ha hpess
  have hn := population_le_pow_digitBits d
  rw [pow_add]
  norm_num
  omega

theorem kernel_precision (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) :
    PESS.QuantumNumericSampler.precision B ≤ inputBits d a + 27 := by
  have hp := precision_of_power_bound B (digitBits d + 6) (kernel_guess_power d a hd ha hpess S B hS hB)
  have hi := digitBits_le_inputBits d a
  omega

/-- The parameter in the actual frequency-to-angle integer programs is
linear in the original complete input length, uniformly over all guesses. -/
theorem kernel_arithmetic_parameter (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) :
    PESS.RawCoefficientCost.parameter (PESS.QuantumNumericSampler.precision B)
      (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).radix ≤ 8 * (inputBits d a + 24) := by
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  have hp := precision_of_power_bound B (digitBits d + 6) (kernel_guess_power d a hd ha hpess S B hS hB)
  have hround := roundsTotal_le D.radix (fun i => D.positive i)
  have hpop := kernelDescription_population d a hd ha hpess
  have hM := kernelPopulation_lt_original_scale d a hd ha hpess
  have hN := population_le_pow_digitBits d
  have hpower : boxPopulation D.radix ≤ 2 ^ (digitBits d + 5) := by
    rw [hpop, pow_add]
    norm_num
    omega
  have hlog := log2_le_of_le_power _ _ hpower
  have hdim := kernel_dimension d a hd ha hpess
  change D.dimension = m at hdim
  change PESS.RawCoefficientCost.parameter _ D.radix ≤ _
  unfold PESS.RawCoefficientCost.parameter
  change PESS.QuantumNumericSampler.precision B + Nat.log2 (boxPopulation D.radix) +
    2 * D.dimension + 6 * PESS.RawCoefficientCost.roundsTotal D.radix + 100 ≤ _
  unfold inputBits
  omega

private theorem loaderCostBound (x y J : ℕ) (hx : x ≤ J) (hy : y ≤ 8 * J) :
    600 * x * y ^ 2 ≤ 38400 * J ^ 3 := by
  calc
    _ ≤ 600 * J * (8 * J) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 600 hx) (Nat.pow_le_pow_left hy 2)
    _ = _ := by ring

/-- Both concrete raw programs obey the same original-input cubic bound.
The frequency register is an input index, not an angle or coefficient oracle. -/
theorem kernel_loader_steps {n q : ℕ} (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (weights : Fin (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension → ZMod q)
    (index : Fin n) :
    let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
    let p := PESS.QuantumNumericSampler.precision B
    (PESS.RawLoaderProgram.alpha p B D.radix weights index).code.steps ≤
      38400 * (inputBits d a + 24) ^ 3 ∧
    (PESS.RawLoaderProgram.beta p B D.radix weights index).code.steps ≤
      38400 * (inputBits d a + 24) ^ 3 := by
  dsimp only
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  have h := PESS.RawCoefficientCost.loader_polynomial_steps (PESS.QuantumNumericSampler.precision B) B D.radix weights index
  have hp := kernel_arithmetic_parameter d a hd ha hpess S B hS hB
  have hm := kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  change PESS.RawCoefficientCost.parameter (PESS.QuantumNumericSampler.precision B) D.radix ≤ _ at hp
  have hi : m + 1 ≤ inputBits d a + 24 := by unfold inputBits; omega
  have hdBound : D.dimension + 1 ≤ inputBits d a + 24 := by
    calc
      D.dimension + 1 = m + 1 := congrArg (fun x => x + 1) hm
      _ ≤ _ := hi
  have hbound := loaderCostBound _ _ _ hdBound hp
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

/-- This counts actual preparation/inverse instructions in the executed word. -/
def sourceCalls (j : ℕ) : ℕ :=
  (amplificationCode j).count Instruction.prepare + (amplificationCode j).count Instruction.inversePrepare

theorem sourceCalls_eq (j : ℕ) : sourceCalls j = 2 * j + 1 := by
  rw [sourceCalls, preparation_calls, inverse_preparation_calls]
  omega

theorem sourceCalls_capped (B j : ℕ) (hj : j < naturalIterationCap B) :
    sourceCalls j ≤ 2 * naturalIterationCap B := by rw [sourceCalls_eq]; omega

theorem instruction_count_capped (B j : ℕ) (hj : j < naturalIterationCap B) :
    (amplificationCode j).length ≤ 4 * naturalIterationCap B := by
  rw [amplificationCode_length]
  omega

/-- One cap for every actual 1024-repeat numeric guess. -/
def sourceCallBudget (Delta : ℕ) : ℕ :=
  ((guessSchedule Delta).map (fun B => 1024 * (2 * naturalIterationCap B))).sum

variable {R : Type*} [Fintype R] [Nonempty R]

theorem sourceCallBudget_le_iterations (Delta : ℕ) :
    sourceCallBudget Delta ≤ 2 * PESS.QuantumNumericSchedule.iterationBudget (R := R) Delta := by
  unfold sourceCallBudget PESS.QuantumNumericSchedule.iterationBudget
  generalize guessSchedule Delta = bs
  induction bs with
  | nil => simp
  | cons B bs ih => simp only [List.map_cons, List.sum_cons]; omega

omit [Fintype R] [Nonempty R] in
/-- The total actual source-call cap inherits the proved original-input
quarter bound of the numeric schedule. -/
theorem kernel_sourceCallBudget (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hSM : S < kernelPopulation d a hd ha hpess)
    (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : visible d a * S ≤ H * boxPopulation d) :
    (sourceCallBudget (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) : ℝ) ≤
      839385088 * (inputBits d a + 7 : ℕ) * (Real.sqrt (boxPopulation d) / S) := by
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  have hpop := kernelDescription_population d a hd ha hpess
  have hSN : S < boxPopulation D.radix := by rw [hpop]; exact hSM
  let c := PESS.CompactBoxSplit.choose D.radix D.positive S hS hSN
  let : Nonempty (PESS.CompactBoxSplit.Right D.radix c.index c.lowSize) :=
    ⟨PESS.CompactBoxSplit.zeroRight D.radix D.positive c.index c.lowSize⟩
  have hc := sourceCallBudget_le_iterations (R := PESS.CompactBoxSplit.Right D.radix c.index c.lowSize)
    (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)
  have hbudget : sourceCallBudget (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) ≤
      2 * kernelSmallIterations d a hd ha hpess S hS := by
    unfold kernelSmallIterations
    dsimp only
    rw [dif_pos hSN]
    change _ ≤ 2 * PESS.QuantumNumericSchedule.iterationBudget (R := PESS.CompactBoxSplit.Right D.radix c.index c.lowSize)
      (PESS.ModularBoxSchedule.threshold (boxPopulation D.radix) S)
    have hpopD : boxPopulation D.radix = kernelPopulation d a hd ha hpess := hpop
    simpa only [hpopD] using hc
  have hb := kernelSmallIterations_input_bound d a hd ha hpess S hS hquarter hbranch
  have hbr : (sourceCallBudget (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) : ℝ) ≤
      2 * (kernelSmallIterations d a hd ha hpess S hS : ℝ) := by exact_mod_cast hbudget
  nlinarith only [hb, hbr]


/-- This is the literal number of phase-estimation time wires. -/
def timeBits (q : ℕ) : ℕ := PESS.QuantumSourceCircuit.indexBits (2 * q ^ 2)

theorem timeBits_le (q L : ℕ) (hq : 0 < q) (h : q ≤ 2 ^ L) :
    timeBits q ≤ 2 * L + 1 := by
  apply indexBits_le _ _ (by positivity)
  calc
    2 * q ^ 2 ≤ 2 * (2 ^ L) ^ 2 := by gcongr
    _ = 2 ^ (2 * L + 1) := by
      rw [show 2 * L + 1 = L + L + 1 by omega, pow_add, pow_add]
      norm_num
      ring

theorem timeBits_valid (q : ℕ) [NeZero q] : q ≤ 2 ^ timeBits q := by
  have h := (PESS.QuantumMeasuredCollision.timeDimension_bounds q).1
  rw [PESS.QuantumMeasuredCollision.timeDimension_power_two] at h
  have hq : 0 < q := NeZero.pos q
  change q ≤ 2 ^ PESS.QuantumSourceCircuit.indexBits (2 * q ^ 2)
  nlinarith only [h, hq]

/-- The actual kernel modulus, rather than a caller-selected modulus, has
binary length bounded by the original digit description. -/
theorem kernel_modulus_power (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess ≤ 2 ^ (digitBits d + 5) := by
  have hq := PESS.IntegerAlgorithm.kernelModulus_lt d a hd ha hpess
  change _ < kernelPopulation d a hd ha hpess at hq
  have hM := kernelPopulation_lt_original_scale d a hd ha hpess
  have hN := population_le_pow_digitBits d
  rw [pow_add]
  norm_num
  omega

theorem kernel_timeBits (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    timeBits (PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess) ≤ 2 * inputBits d a + 11 := by
  have h := timeBits_le _ _ (PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess)
    (kernel_modulus_power d a hd ha hpess)
  have hi := digitBits_le_inputBits d a
  omega

/-- Actual emitted native phase-measurement events: the Hadamard word,
the modular-addition words, and the native inverse-QFT ledger. -/
noncomputable def phaseGateCount (q n : ℕ) [NeZero q] (hq : q ≤ 2 ^ n) : ℕ :=
  (PESS.QuantumHadamard.circuit n).length + PESS.QuantumNativeShift.shiftEventCount q n hq +
    QuantumAlg.ResourcePool.count (model := .quantum QuantumAlg.AlgorithmGate.model .empty)
      (.gate QuantumAlg.AlgorithmGate.Coordinate.singleQubit)
      (QuantumAlg.QuantumFourierTransform.Native.inverseCircuit .empty n).eventCost +
    QuantumAlg.ResourcePool.count (model := .quantum QuantumAlg.AlgorithmGate.model .empty)
      (.gate QuantumAlg.AlgorithmGate.Coordinate.cnot)
      (QuantumAlg.QuantumFourierTransform.Native.inverseCircuit .empty n).eventCost

theorem phaseGateCount_bound (q n : ℕ) [NeZero q] (hq : q ≤ 2 ^ n) :
    phaseGateCount q n hq ≤ 6009 * (n + 1) ^ 3 := by
  have hs := PESS.QuantumNativeShift.shift_event_count_polynomial q n hq
  have hf := PESS.QuantumNativeQFT.total_gate_count_bound n
  unfold phaseGateCount
  rw [PESS.QuantumHadamard.circuit_length]
  nlinarith only [hs, hf, Nat.zero_le n]

/-- The emitted measurement circuit uses the valid native branch and has a
cubic bound in the complete original input length. -/
theorem kernel_phaseGateCount (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    let q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess
    letI : NeZero q := ⟨(PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    phaseGateCount q (timeBits q) (timeBits_valid q) ≤ 6009 * (2 * inputBits d a + 12) ^ 3 := by
  dsimp only
  let q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have hw := kernel_timeBits d a hd ha hpess
  change timeBits q ≤ 2 * inputBits d a + 11 at hw
  have hplus : timeBits q + 1 ≤ 2 * inputBits d a + 12 := by omega
  exact (phaseGateCount_bound q (timeBits q) (timeBits_valid q)).trans
    (Nat.mul_le_mul_left 6009 (Nat.pow_le_pow_left hplus 3))

/-- Both physical words of the modular-shift circuit, including its borrowed
helper bits, fit in this explicit linear number of wires. -/
theorem kernel_phaseWires (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    PESS.QuantumNativeShift.interfaceWidth
      (timeBits (PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess)) ≤ 4 * inputBits d a + 22 := by
  rw [PESS.QuantumNativeShift.qubit_count]
  have h := kernel_timeBits d a hd ha hpess
  omega

/-- Angle words for every executed guess have the same original-input bound. -/
theorem kernel_angleBits (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) :
    PESS.QuantumAngleEncoding.width (PESS.QuantumNumericSampler.precision B) ≤ inputBits d a + 32 := by
  have h := kernel_precision d a hd ha hpess S B hS hB
  unfold PESS.QuantumAngleEncoding.width
  omega


/-- The actual power-of-two source register is bounded before native
arithmetic word widths are chosen. -/
theorem kernel_sourceDimension_power (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    PESS.QuantumPaddedExecution.sourceDimension (PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess) ≤
      2 ^ (digitBits d + 6) := by
  let q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have hR := (PESS.QuantumPaddedExecution.sourceDimension_bounds q).2.le
  have hq := kernel_modulus_power d a hd ha hpess
  change q ≤ 2 ^ (digitBits d + 5) at hq
  have ht : 2 * q ≤ 2 ^ (digitBits d + 6) := by
    calc
      _ ≤ 2 * 2 ^ (digitBits d + 5) := Nat.mul_le_mul_left 2 hq
      _ = _ := by
        conv_rhs => rw [show digitBits d + 6 = (digitBits d + 5) + 1 by omega, pow_succ]
        exact Nat.mul_comm _ _
  exact hR.trans ht

/-- The native compiler's complete arithmetic width parameter is linear in
the original input length, including its guess, modulus and padded source
register logs. This holds uniformly over every executed guess. -/
theorem kernel_word_parameter (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) :
    PESS.LoaderWidthBound.parameter (q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess)
      (PESS.QuantumNumericSampler.precision B) B
      (PESS.QuantumPaddedExecution.sourceDimension (PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess))
      (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).radix + 1 ≤
        12 * (inputBits d a + 30) := by
  have hbase := kernel_arithmetic_parameter d a hd ha hpess S B hS hB
  have hlogB := log2_le_of_le_power _ _ (kernel_guess_power d a hd ha hpess S B hS hB)
  have hlogq := log2_le_of_le_power _ _ (kernel_modulus_power d a hd ha hpess)
  have hlogR := log2_le_of_le_power _ _ (kernel_sourceDimension_power d a hd ha hpess)
  have hi := digitBits_le_inputBits d a
  unfold PESS.LoaderWidthBound.parameter
  unfold PESS.RawCoefficientCost.parameter PESS.RawCoefficientCost.roundsTotal at hbase
  omega


/-- Native arithmetic gates and active physical bits of either actual
frequency-to-angle circuit are polynomial in the original input encoding.
The native count uses X/CNOT/Toffoli events; no coherent table or arbitrary
function is hidden in this source-loader bound. -/
theorem kernel_native_resources (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (weights : Fin (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess)) (beta : Bool) :
    let q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess
    let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
    let p := PESS.QuantumNumericSampler.precision B
    letI : NeZero q := ⟨(PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (PESS.NativeLoaderExecution.circuit p B (PESS.QuantumPaddedExecution.sourceDimension q)
      beta D.radix weights).eventCost.card ≤ 10 ^ 18 * 12 ^ 15 * (inputBits d a + 30) ^ 15 ∧
    PESS.NativeLoaderExecution.physicalBits p B (PESS.QuantumPaddedExecution.sourceDimension q)
      beta D.radix weights ≤ 10 ^ 18 * 12 ^ 15 * (inputBits d a + 30) ^ 15 := by
  dsimp only
  let q := PESS.IntegerAlgorithm.kernelModulus d a hd ha hpess
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  letI : NeZero q := ⟨(PESS.IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have he := PESS.NativeLoaderResources.event_polynomial (PESS.QuantumNumericSampler.precision B)
    B (PESS.QuantumPaddedExecution.sourceDimension q) beta D.radix weights
  have hm := PESS.NativeLoaderResources.physicalBits_polynomial (PESS.QuantumNumericSampler.precision B)
    B (PESS.QuantumPaddedExecution.sourceDimension q) beta D.radix weights
  have hp := kernel_word_parameter d a hd ha hpess S B hS hB
  have hscale := Nat.mul_le_mul_left (10 ^ 18) (Nat.pow_le_pow_left hp 15)
  have hcost : 10 ^ 18 * (PESS.LoaderWidthBound.parameter (q := q)
      (PESS.QuantumNumericSampler.precision B) B (PESS.QuantumPaddedExecution.sourceDimension q) D.radix + 1) ^ 15 ≤
      10 ^ 18 * 12 ^ 15 * (inputBits d a + 30) ^ 15 := by
    calc
      _ ≤ 10 ^ 18 * (12 * (inputBits d a + 30)) ^ 15 := hscale
      _ = _ := by rw [mul_pow]; ring
  exact ⟨he.trans hcost, hm.trans hcost⟩

end PESS.NumericSamplerResources
