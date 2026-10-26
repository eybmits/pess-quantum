module

public import PESS.CoreResourceExecution
public import PESS.DenseHybridResources
public import PESS.ClassicalOrdinaryProgram

@[expose] public section

/-! Uniform original-input bounds for the actual core native descriptors. -/

namespace PESS.NativeCoreWidths

open scoped BigOperators
open CarryCore CoreProductEncoding StabilityReductions StabilityProfile MainResourceBounds StabilityFourier

set_option maxHeartbeats 2500000

theorem program_length {X : Type*} {f : X → ℤ} (D : Description X f) :
    (CountingOrdinaryBridge.descriptionProgram D).length = D.dimension := by
  simp [CountingOrdinaryBridge.descriptionProgram, CountingOrdinaryBridge.program,
    CoreCountingTransport.descriptionInput, CoreCountingTransport.input]

variable {m : ℕ} (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
variable (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
variable (tag : CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)

def description := familyDescription (orderedD d a) (orderedA d a)
  (fun i => le_trans (by decide) (hd (StabilityOrdering.ordering d a i)))
  (familyPlan d a hd ha hpess).val tag

theorem dimension_bound : (description d a hd ha hpess tag).dimension ≤ m + 1 :=
  CoreResourceWidths.family_dimension _ _ _ _ _

theorem width_bound : DenseHybridResources.width
    (CountingOrdinaryBridge.descriptionProgram (description d a hd ha hpess tag)) ≤
      2 * (inputBits d a + 10) ^ 2 := by
  have hw := CoreResourceWidths.ordered_family_inputWidth d a hd ha hpess tag
  change DenseWholeCost.inputWidth
    (CountingOrdinaryBridge.descriptionProgram (description d a hd ha hpess tag)) ≤
      (inputBits d a + 10) ^ 2 at hw
  have hm := dimension_bound d a hd ha hpess tag
  have hi : m + 1 ≤ inputBits d a + 10 := by unfold inputBits; omega
  have hpow : inputBits d a + 10 ≤ (inputBits d a + 10) ^ 2 := Nat.le_self_pow (by decide) _
  unfold DenseHybridResources.width DenseHybridPrimeResources.inputWidth
  rw [program_length]
  change DenseWholeCost.inputWidth _ + _ ≤ _
  omega

theorem factor_bound : DenseHybridResources.factor
    (CountingOrdinaryBridge.descriptionProgram (description d a hd ha hpess tag)) ≤
      549755813888 * (inputBits d a + 10) ^ 6 := by
  have hw := Nat.pow_le_pow_left (width_bound d a hd ha hpess tag) 3
  unfold DenseHybridResources.factor
  nlinarith

theorem bitSize_bound (j : Fin (description d a hd ha hpess tag).dimension) :
    ((description d a hd ha hpess tag).radix j - 1).size ≤ (inputBits d a + 10) ^ 2 := by
  let D := description d a hd ha hpess tag
  have hs : (D.radix j - 1).size ≤ ∑ k, (D.radix k - 1).size :=
    Finset.single_le_sum (f := fun k : Fin D.dimension => (D.radix k - 1).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [← CoreResourceWidths.description_programBits] at hs
  have hw := CoreResourceWidths.ordered_family_inputWidth d a hd ha hpess tag
  change DenseWholeCost.inputWidth (CountingOrdinaryBridge.descriptionProgram D) ≤
    (inputBits d a + 10) ^ 2 at hw
  change (D.radix j - 1).size ≤ _
  unfold DenseWholeCost.inputWidth DenseAlgorithmParameters.width at hw
  omega

theorem construction_bound : (ClassicalOrdinaryProgram.construct (description d a hd ha hpess tag)).2 ≤
    160 * (inputBits d a + 10) ^ 5 := by
  have hc := ClassicalOrdinaryProgram.construct_cost (description d a hd ha hpess tag)
    ((inputBits d a + 10) ^ 2) (bitSize_bound d a hd ha hpess tag)
  have hm := dimension_bound d a hd ha hpess tag
  have hi : m + 1 ≤ inputBits d a + 10 := by unfold inputBits; omega
  let I := inputBits d a + 10
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hs : (I ^ 2 + 1) ^ 2 ≤ 4 * I ^ 4 := by nlinarith [Nat.one_le_pow 2 I hI]
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (hm.trans hi)) hs
  exact hc.trans (by dsimp [I] at hp; nlinarith only [hp])

end PESS.NativeCoreWidths
