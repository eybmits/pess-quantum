module

public import PESS.NativeSmallBoxExecution

@[expose] public section

/-! Live classical tables and active quantum workspace for the fully
preprocessed small branch. -/

namespace PESS.NativeSmallBoxExecution

open CarryCore CompactBoxSplit StabilityProfile HybridExecution QuantumUniformSolver

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)

theorem fromChoice_space {S : ℕ} (c : Choice d S) (Delta bits records : ℕ)
    (hsource : ∀B ∈ guessSchedule Delta,
      NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B ≤ bits)
    (hquery : CompactExecutionBounds.activeCap (q := q) d c.index c.lowSize
      (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 ≤ bits)
    (hrecords : CompactMeasuredExecution.recordsCap d c.index c.lowSize
      (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 ≤ records)
    (hcopy : 2*m+3 ≤ records) :
    (fromChoice d a hd c Delta).SpaceBound bits
      (tableFootprint (m := m) (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1.data.size+records) := by
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let table := (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1
  have ha := afterTable_space d a hd c.index c.lowSize c.positive c.withinDigit table
    Delta bits records hsource hquery hrecords hcopy
  have hr := Execution.retain_space _ (tableFootprint (m := m) table.data.size) _ _ ha
  apply Execution.prepend_space _ _ _ _ _ hr
  exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩

end PESS.NativeSmallBoxExecution

namespace PESS.KernelSmallBoxSpace

open CarryCore CompactBoxSplit StabilityProfile StabilityFourier MainResourceBounds
open NumericSamplerResources NativeCompactCost QuantumUniformSolver HybridExecution
open NativeSmallBoxExecution

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus

variable {m : ℕ}

theorem kernel_small_space (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (small D.radix weights D.positive S hS hSM
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)).SpaceBound
      (NativeSamplerSpace.inputPolynomial (inputBits d a)) (1000*S*(inputBits d a+30)^2) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  let table := chosenTable D.radix weights D.positive S hS hSM
  let Delta := ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S
  let I := inputBits d a
  have hm := kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  have hmI : D.dimension+1 ≤ I+30 := by rw [hm]; unfold I inputBits; omega
  have hcaps := KernelNativeSmallSpace.kernel_caps d a hd ha hpess S hS hSM weights
  have htable : (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).1 = table :=
    CompactPreprocessing.prepare_output D.radix weights c.index c.lowSize c.positive
  have hQ : CompactExecutionBounds.activeCap (q := q) D.radix c.index c.lowSize
      (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).1 ≤
      NativeSamplerSpace.inputPolynomial I := by rw [htable]; exact hcaps.1
  have hR : CompactMeasuredExecution.recordsCap D.radix c.index c.lowSize
      (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).1 ≤ 64*S*(I+30) := by
    rw [htable]
    exact hcaps.2
  have hSI : I+30 ≤ S*(I+30) := by simpa using Nat.mul_le_mul_right (I+30) hS
  have hcopy : 2*D.dimension+3 ≤ 64*S*(I+30) := by nlinarith only [hmI, hSI]
  have hc := fromChoice_space D.radix weights D.positive c Delta
    (NativeSamplerSpace.inputPolynomial I) (64*S*(I+30))
    (fun B hB => NativeSamplerSpace.kernel_activeBits d a hd ha hpess S B hS hB weights)
    hQ hR hcopy
  have hN := chosenTable_size D.radix weights D.positive S hS hSM
  have hN' : table.data.size ≤ S := hN
  have hF : tableFootprint (m := D.dimension) table.data.size ≤ 16*S*(I+30) := by
    unfold tableFootprint
    calc
      _ ≤ 8*(I+30)*(S+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hmI) (Nat.succ_le_succ hN')
      _ ≤ 8*(I+30)*(2*S) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hW : I+30 ≤ (I+30)^2 := Nat.le_pow (by decide)
  have hSW := Nat.mul_le_mul_left S hW
  have hbound : tableFootprint (m := D.dimension)
      (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).1.data.size+
      64*S*(I+30) ≤ 1000*S*(I+30)^2 := by
    rw [htable]
    nlinarith only [hF, hSW]
  rw [small, ClassicalCompactChoice.chooseRun_value]
  apply Execution.prepend_space
  · exact Execution.space_mono _ hc le_rfl hbound
  · exact ⟨Nat.zero_le _, by nlinarith only [hmI, hSI, hSW]⟩

end PESS.KernelSmallBoxSpace
