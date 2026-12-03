module

public import PESS.CompactWordPredicateResources
public import PESS.LiveTableResources

@[expose] public section

/-!
# Original-input bounds for the actual compact witness programs

The query parameter is computed from the chosen split and its retained
dictionary. Its word width, instruction count, native arithmetic events,
coherent reads and active registers therefore have no oracle-cost premise.
-/

namespace PESS.NativeCompactCost

open scoped BigOperators
open CarryCore KernelDomain StabilityProfile StabilityFourier CompactBoxSplit MainResourceBounds
open NumericSamplerResources

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

variable {m q : ℕ} [NeZero q]

def chosenTable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) :=
  let c := choose d hd S hS hSN
  CompactDictionary.prepared (split d a c.index c.lowSize c.positive)
    ModularBoxSchedule.code (leftInputs d c.index c.lowSize)

def chosenQuerySize (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) : ℕ :=
  let c := choose d hd S hS hSN
  CompactWordPredicateResources.querySize (q := q) d c.index c.lowSize (chosenTable d a hd S hS hSN)

theorem chosenTable_size (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    (chosenTable d a hd S hS hSN).data.size ≤ S := by
  exact LiveTableResources.chosen_left_records d hd S hS hSN _

theorem chosenQuerySize_bound (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (L K : ℕ) (hpop : boxPopulation d ≤ 2 ^ L) (hq : q ≤ 2 ^ K) :
    chosenQuerySize d a hd S hS hSN ≤ 9 * m + 17 * L + 4 * K + 120 := by
  let c := choose d hd S hS hSN
  exact CompactWordPredicateResources.querySize_from_population_bound d c.index c.lowSize
    (chosenTable d a hd S hS hSN) hd c.withinDigit L K
    ((chosenTable_size d a hd S hS hSN).trans hSN.le) hpop hq

omit [NeZero q] in
theorem kernel_population_power (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix ≤ 2 ^ (digitBits d + 5) := by
  rw [kernelDescription_population]
  have hM := kernelPopulation_lt_original_scale d a hd ha hpess
  have hN := population_le_pow_digitBits d
  rw [pow_add]
  norm_num
  omega

omit [NeZero q] in
theorem kernel_chosenQuerySize (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    chosenQuerySize D.radix weights D.positive S hS hSM ≤ 30 * (inputBits d a + 10) := by
  dsimp only
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  have hb := chosenQuerySize_bound D.radix weights D.positive S hS hSM
    (digitBits d + 5) (digitBits d + 5)
    (kernel_population_power d a hd ha hpess) (kernel_modulus_power d a hd ha hpess)
  have hm := kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  apply hb.trans
  rw [hm]
  unfold inputBits
  omega

end PESS.NativeCompactCost
