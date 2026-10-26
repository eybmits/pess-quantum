module

public import PESS.NativeSmallBudget

@[expose] public section

/-! Uniform live-space bounds for the actual adaptive native small schedule. -/

namespace PESS.KernelNativeSmallSpace

open CarryCore CompactBoxSplit StabilityProfile StabilityFourier MainResourceBounds
open NumericSamplerResources NativeCompactCost KernelCompactExecutionBounds
open QuantumUniformSolver HybridExecution

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

private theorem cubic_dominated (I : ℕ) :
    10^12*(I+30)^3 ≤ NativeSamplerSpace.inputPolynomial I := by
  have hp : (I+30)^3 ≤ (I+30)^15 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold NativeSamplerSpace.inputPolynomial
  omega

private theorem active_arithmetic (B t b active I : ℕ)
    (hB : B ≤ 30*(I+10)) (ht : t ≤ I+11) (hb : b ≤ I+8)
    (ha : active ≤ 16*(b+1)+4) :
    max t (max active (32768*B^3)) ≤ NativeSamplerSpace.inputPolynomial I := by
  have hc := Nat.pow_le_pow_left hB 3
  have hp : (I+10)^3 ≤ (I+30)^3 := Nat.pow_le_pow_left (by omega) 3
  have hlin : I+30 ≤ (I+30)^3 := Nat.le_pow (by omega)
  have hB3 : B^3 ≤ 27000*(I+30)^3 := by
    calc
      _ ≤ (30*(I+10))^3 := hc
      _ = 27000*(I+10)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  apply le_trans (b := 10^12*(I+30)^3) _ (cubic_dominated I)
  exact max_le (by omega) (max_le (by omega) (by omega))

private theorem records_arithmetic (N dim L S I : ℕ)
    (hN : N ≤ S) (hS : 1 ≤ S) (hL : L ≤ I+5) (hm : dim ≤ I) :
    2*(N*(L+2)+1)+N+2*dim+16*(dim+1) ≤ 64*S*(I+30) := by
  have hm1 := Nat.mul_le_mul hN (show L+2 ≤ I+7 by omega)
  have hSI := Nat.mul_le_mul_right (I+30) hS
  nlinarith

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus
  NativeSearchReflection.activeBits

variable {m : ℕ}

theorem kernel_caps (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    let c := choose D.radix D.positive S hS hSM
    let table := chosenTable D.radix weights D.positive S hS hSM
    CompactExecutionBounds.activeCap (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
      D.radix c.index c.lowSize table ≤ NativeSamplerSpace.inputPolynomial (inputBits d a) ∧
    CompactMeasuredExecution.recordsCap D.radix c.index c.lowSize table ≤ 64*S*(inputBits d a+30) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  let table := chosenTable D.radix weights D.positive S hS hSM
  have hI := digitBits_le_inputBits d a
  have hm := kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  have hdim : D.dimension ≤ inputBits d a := by rw [hm]; unfold inputBits; omega
  have hpop := kernel_population_power d a hd ha hpess
  have hs := search_bits_of_population D.radix D.positive c.index c.lowSize (digitBits d+5) hpop
  have hN := chosenTable_size D.radix weights D.positive S hS hSM
  have ht : CompactSearchExecution.ticketBits (Right D.radix c.index c.lowSize) ≤ inputBits d a+11 := by omega
  have hb : NativeSearchReflection.bits (Right D.radix c.index c.lowSize) ≤ inputBits d a+8 := by omega
  constructor
  · exact active_arithmetic _ _ (NativeSearchReflection.bits (Right D.radix c.index c.lowSize)) _ _
      (kernel_chosenQuerySize d a hd ha hpess S hS hSM weights)
      ht hb (NativeSearchReflection.activeBits_bound _)
  · have hlog : table.data.size.log2 ≤ inputBits d a+5 :=
      (CoreResourceExecution.log2_le_of_le_power _ _ (hN.trans (hSM.le.trans hpop))).trans
        (by omega)
    exact records_arithmetic _ _ _ _ _ hN hS hlog hdim

theorem kernel_schedule_space (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    let c := choose D.radix D.positive S hS hSM
    letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
    let table := chosenTable D.radix weights D.positive S hS hSM
    (NativeSmallExecution.schedule D.radix weights D.positive c.index c.lowSize c.positive table
      (guessSchedule (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
      (fun B hB => NativeNumericSchedule.guesses_positive _ B hB)).SpaceBound
        (NativeSamplerSpace.inputPolynomial (inputBits d a)) (64*S*(inputBits d a+30)) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
  have hc := kernel_caps d a hd ha hpess S hS hSM weights
  apply NativeSmallExecution.schedule_space
  · intro B hB
    exact NativeSamplerSpace.kernel_activeBits d a hd ha hpess S B hS hB weights
  · exact hc.1
  · exact hc.2

end PESS.KernelNativeSmallSpace
