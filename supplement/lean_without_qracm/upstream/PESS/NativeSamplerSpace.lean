module

public import PESS.NativeSamplerCost
public import PESS.NativeHadamard

@[expose] public section

/-!
# Reusable active storage for the numerical sampler

Each width below comes from a concrete native register interface. The
arithmetic frame includes its input, angle output, and every compiled work
bit; its flag is an additional spectator. Reflection work is cleaned, and
phase estimation uses the actual two-word native shift interface. Sequential
calls reuse the same allocation, so amplification iterations and repetitions
affect time but do not multiply the peak number of active bits.
-/

namespace PESS.NativeSamplerSpace

open scoped BigOperators
open QuantumPreparation QuantumSourceCircuit QuantumPaddedExecution QuantumExcessExecution
open QuantumAngleEncoding QuantumUniformSolver NumericSamplerResources MainResourceBounds
open StabilityProfile StabilityFourier StabilityDispatch StabilityBranchBudget

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

/-- The source index, angle workspace, and flag. -/
def logicalBits (p : ℕ) : ℕ := indexBits q + width p + 1

/-- Every physical arithmetic wire, plus its entangled flag spectator. -/
def loaderBits (p B : ℕ) (beta : Bool) : ℕ :=
  NativeLoaderExecution.physicalBits p B (sourceDimension q) beta d a + 1

/-- The three rotations reuse their cleaned arithmetic workspace. -/
def preparationBits (p B : ℕ) : ℕ :=
  max (logicalBits (q := q) p)
    (max (loaderBits d a p B false) (loaderBits d a p B true))

/-- The native zero predicate frame, with the already clean angle word. -/
def reflectionBits (p : ℕ) : ℕ :=
  NativeZeroReflection.physicalBits (indexBits q) + width p

/-- The native two-word phase interface is allocated beside the source
registers. This conservative allocation retains the clean angle word too. -/
def measurementBits (p : ℕ) : ℕ :=
  logicalBits (q := q) p + QuantumNativeShift.interfaceWidth (timeBits q)

/-- Binary loop counters, the sampled iteration, fair bits, and measurement
results. Eleven bits suffice for the fixed 1024-attempt repetition counter. -/
def controlBits (p B : ℕ) : ℕ :=
  2 * (B.log2 + 6) + 11 + timeBits q + indexBits q + p

/-- Peak allocation for one source instruction, before the shared controller. -/
def instructionBits (p B : ℕ) : Instruction → ℕ
  | .prepare | .inversePrepare => preparationBits d a p B
  | .zeroPhase => reflectionBits (q := q) p
  | .markPhase => logicalBits (q := q) p

/-- Sequential execution takes a maximum; it does not retain prior scratch. -/
def codeBits (p B : ℕ) : List Instruction → ℕ
  | [] => logicalBits (q := q) p
  | op :: rest => max (instructionBits d a p B op) (codeBits p B rest)

/-- A fixed allocation works for every amplification depth at this scale. -/
def activeBits (p B : ℕ) : ℕ :=
  controlBits (q := q) p B + max (preparationBits d a p B)
    (max (reflectionBits (q := q) p) (measurementBits (q := q) p))

private theorem logical_le_preparation (p B : ℕ) :
    logicalBits (q := q) p ≤ preparationBits d a p B := le_max_left _ _

private theorem instructionBits_le_peak (p B : ℕ) (op : Instruction) :
    instructionBits d a p B op ≤ max (preparationBits d a p B)
      (max (reflectionBits (q := q) p) (measurementBits (q := q) p)) := by
  cases op with
  | prepare | inversePrepare => exact le_max_left _ _
  | zeroPhase => exact (le_max_left _ _).trans (le_max_right _ _)
  | markPhase => exact (logical_le_preparation d a p B).trans (le_max_left _ _)

theorem codeBits_le_peak (p B : ℕ) (code : List Instruction) :
    codeBits d a p B code ≤ max (preparationBits d a p B)
      (max (reflectionBits (q := q) p) (measurementBits (q := q) p)) := by
  induction code with
  | nil => exact (logical_le_preparation d a p B).trans (le_max_left _ _)
  | cons op rest ih => exact max_le (instructionBits_le_peak d a p B op) ih

/-- The complete attempted sample allocates a controller, executes the
literal amplification code, and then reuses workspace for phase measurement. -/
def attemptBits (B j : ℕ) : ℕ :=
  controlBits (q := q) (QuantumNumericSampler.precision B) B +
    max (codeBits d a (QuantumNumericSampler.precision B) B (amplificationCode j))
      (measurementBits (q := q) (QuantumNumericSampler.precision B))

theorem attemptBits_le_active (B j : ℕ) :
    attemptBits d a B j ≤ activeBits d a (QuantumNumericSampler.precision B) B := by
  unfold attemptBits activeBits
  apply Nat.add_le_add_left
  exact max_le (codeBits_le_peak d a _ _ _)
    ((le_max_right _ _).trans (le_max_right _ _))

/-- The sampled iteration has an explicit binary bound in the guess size. -/
theorem iteration_fits (B j : ℕ) (hB : 0 < B) (hj : j < naturalIterationCap B) :
    j < 2 ^ (B.log2 + 6) := by
  have hs := Nat.sqrt_le_self B
  have hn := (naturalIterationCap_rounding B).1
  have hpow := Nat.lt_log2_self (n := B)
  have hc : naturalIterationCap B ≤ 32 * B := by nlinarith
  have he : 32 * 2 ^ (B.log2 + 1) = 2 ^ (B.log2 + 6) := by
    simp only [pow_add]
    norm_num
    ring
  exact hj.trans_le (hc.trans (by rw [← he]; exact Nat.mul_le_mul_left 32 hpow.le))

/-- This polynomial bounds actual physical and controller bits. -/
def inputPolynomial (I : ℕ) : ℕ := 10 ^ 20 * 12 ^ 15 * (I + 30) ^ 15

attribute [local irreducible] NativeLoaderExecution.builder RawLoaderProgram.alpha
  RawLoaderProgram.beta RawCoefficientProgram.padded NativeZeroReflection.program
  IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus

/-- Generic register bounds are separated from expensive dependent circuit
construction, so specialization keeps the emitted SSA widths symbolic. -/
theorem activeBits_of_bounds (p B I : ℕ)
    (halpha : NativeLoaderExecution.physicalBits p B (sourceDimension q) false d a ≤
      10 ^ 18 * 12 ^ 15 * (I + 30) ^ 15)
    (hbeta : NativeLoaderExecution.physicalBits p B (sourceDimension q) true d a ≤
      10 ^ 18 * 12 ^ 15 * (I + 30) ^ 15)
    (hp : p ≤ I + 27) (hr : indexBits q ≤ I + 5)
    (ht : timeBits q ≤ 2 * I + 11) (hB : B.log2 ≤ I + 6)
    (hphase : QuantumNativeShift.interfaceWidth (timeBits q) ≤ 4 * I + 22) :
    activeBits d a p B ≤ inputPolynomial I := by
  let J := I + 30
  let K := 10 ^ 18 * 12 ^ 15 * J ^ 15
  have hJ : 1 ≤ J := by unfold J; omega
  have hJ15 : J ≤ J ^ 15 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 15 by decide)
  have hc : controlBits (q := q) p B ≤ 6 * J := by
    unfold controlBits J
    omega
  have hl : logicalBits (q := q) p ≤ 2 * J := by
    unfold logicalBits width J
    omega
  have hz := NativeZeroReflection.physicalBits_bound (indexBits q)
  have hf : reflectionBits (q := q) p ≤ 20 * J := by
    unfold reflectionBits width J
    omega
  have hm : measurementBits (q := q) p ≤ 6 * J := by
    unfold measurementBits J
    unfold J at hl
    omega
  have hprep : preparationBits d a p B ≤ K + 2 * J := by
    unfold preparationBits
    refine max_le (hl.trans (Nat.le_add_left _ _)) (max_le ?_ ?_)
    · change NativeLoaderExecution.physicalBits p B (sourceDimension q) false d a + 1 ≤ _
      change _ ≤ K at halpha
      omega
    · change NativeLoaderExecution.physicalBits p B (sourceDimension q) true d a + 1 ≤ _
      change _ ≤ K at hbeta
      omega
  have hpeak : max (preparationBits d a p B)
      (max (reflectionBits (q := q) p) (measurementBits (q := q) p)) ≤ K + 20 * J := by
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hactive : activeBits d a p B ≤ K + 26 * J := by
    unfold activeBits
    omega
  have hmul := Nat.mul_le_mul_left 26 hJ15
  calc
    _ ≤ K + 26 * J := hactive
    _ ≤ (10 ^ 18 * 12 ^ 15 + 26) * J ^ 15 := by unfold K; nlinarith only [hmul]
    _ ≤ 10 ^ 20 * 12 ^ 15 * J ^ 15 :=
      Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := rfl

/-- Every actual guessed scale has polynomial peak active storage in the
complete original input length, independent of its amplification depth. -/
theorem kernel_activeBits (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S B : ℕ) (hS : 1 ≤ S)
    (hB : B ∈ guessSchedule (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    activeBits D.radix weights (QuantumNumericSampler.precision B) B ≤ inputPolynomial (inputBits d a) := by
  dsimp only
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have hr : indexBits q ≤ inputBits d a + 5 := by
    have hb := indexBits_le q (digitBits d + 5)
      (IntegerAlgorithm.kernelModulus_pos d a hd ha hpess) (kernel_modulus_power d a hd ha hpess)
    exact hb.trans (Nat.add_le_add_right (digitBits_le_inputBits d a) 5)
  have hlog : B.log2 ≤ inputBits d a + 6 :=
    (CoreResourceExecution.log2_le_of_le_power _ _ (kernel_guess_power d a hd ha hpess S B hS hB)).trans
      (Nat.add_le_add_right (digitBits_le_inputBits d a) 6)
  exact activeBits_of_bounds D.radix weights (QuantumNumericSampler.precision B) B (inputBits d a)
    (kernel_native_resources d a hd ha hpess S B hS hB weights false).2
    (kernel_native_resources d a hd ha hpess S B hS hB weights true).2
    (kernel_precision d a hd ha hpess S B hS hB) hr
    (kernel_timeBits d a hd ha hpess) hlog (kernel_phaseWires d a hd ha hpess)

end PESS.NativeSamplerSpace
