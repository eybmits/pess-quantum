module

public import PESS.NativeCompactCost
public import PESS.CompactExecutionBounds
public import PESS.NativeSamplerCost

@[expose] public section

/-! The actual compact execution's work and live tables in original input bits. -/

namespace PESS.KernelCompactExecutionBounds

open scoped BigOperators
open CarryCore CompactBoxSplit StabilityProfile StabilityFourier MainResourceBounds
open NumericSamplerResources NativeCompactCost CompactExecutionBounds

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

theorem search_bits_of_population {m : ℕ} (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (i : Fin m) (h L : ℕ) (hp : boxPopulation d ≤ 2 ^ L) :
    NativeSearchReflection.bits (Right d i h) ≤ L + 3 ∧
      CompactSearchExecution.ticketBits (Right d i h) ≤ L + 6 := by
  have hright : Fintype.card (Right d i h) ≤ 2 ^ (L+1) := by
    rw [KernelDomain.digitBox_card]
    have hb := CompactWordPredicateResources.right_population_le d i h hd
    rw [pow_succ]
    omega
  have hpos : 0 < Fintype.card (Right d i h) := by
    rw [KernelDomain.digitBox_card]
    exact Finset.prod_pos (fun j _ => lt_of_lt_of_le (by decide)
      (CompactWordWidth.right_positive d hd i h j))
  have hi := indexBits_le _ _ hpos hright
  have ht := precision_of_power_bound _ _ hright
  constructor
  · unfold NativeSearchReflection.bits
    omega
  · unfold CompactSearchExecution.ticketBits QuantumNumericSampler.precision at *
    omega

private theorem work_polynomial (B t b diff I : ℕ)
    (hB : B ≤ 30*(I+10)) (ht : t ≤ I+11) (hb : b ≤ I+8)
    (hdiff : diff ≤ 150*(b+1)+30) :
    2*t+2*b+52*B+diff+524288*B^3+104*B ≤ 10^12*(I+30)^3 := by
  have hp := Nat.pow_le_pow_left hB 3
  have hpow : (I+10)^3 ≤ (I+30)^3 := Nat.pow_le_pow_left (by omega) 3
  have hlin : I+30 ≤ (I+30)^3 := Nat.le_pow (by omega)
  have hB3 : B^3 ≤ 27000*(I+30)^3 := by
    calc
      _ ≤ (30*(I+10))^3 := hp
      _ = 27000*(I+10)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  omega

private theorem source_dominates (I : ℕ) :
    10^12*(I+30)^3 ≤ NativeSamplerCost.inputPolynomial I := by
  have hp : (I+30)^3 ≤ (I+30)^15 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold NativeSamplerCost.inputPolynomial
  omega

variable {m : ℕ}

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus
  NativeSearchReflection.reflectionEvents

theorem kernel_workScale (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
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
    workScale (q := IntegerAlgorithm.kernelModulus d a hd ha hpess) D.radix c.index c.lowSize
      (chosenTable D.radix weights D.positive S hS hSM) ≤
        NativeSamplerCost.inputPolynomial (inputBits d a) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
  have hB := kernel_chosenQuerySize d a hd ha hpess S hS hSM weights
  have hs := search_bits_of_population D.radix D.positive c.index c.lowSize (digitBits d+5)
    (kernel_population_power d a hd ha hpess)
  have hI := digitBits_le_inputBits d a
  have ht : CompactSearchExecution.ticketBits (Right D.radix c.index c.lowSize) ≤ inputBits d a+11 := by omega
  have hb : NativeSearchReflection.bits (Right D.radix c.index c.lowSize) ≤ inputBits d a+8 := by omega
  exact (work_polynomial _ _ _ _ _ hB ht hb (NativeSearchReflection.reflectionEvents_bound _)).trans
    (source_dominates (inputBits d a))

end PESS.KernelCompactExecutionBounds
