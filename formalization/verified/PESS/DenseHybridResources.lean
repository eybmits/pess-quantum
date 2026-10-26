module

public import PESS.DenseHybridRun

@[expose] public section

/-! Same-history complete dense native/read/classical work bounds. -/

namespace PESS.DenseHybridResources

open CountingBitAdditive CountingBitSplit CompactBoxSplit HybridExecution
open DenseAlgorithmBinTrace DenseHybridRun

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def width (program : CountingBitAdditive.Program) : ℕ := DenseHybridPrimeResources.inputWidth program

def factor (program : CountingBitAdditive.Program) : ℕ := 68719476736 * width program ^ 3

theorem width_pos (program : CountingBitAdditive.Program) : 1 ≤ width program := by
  unfold width DenseHybridPrimeResources.inputWidth DenseWholeCost.inputWidth DenseAlgorithmParameters.width
  omega

theorem factor_pos (program : CountingBitAdditive.Program) : 1 ≤ factor program := by
  have h := Nat.one_le_pow 3 _ (width_pos program)
  unfold factor
  omega

theorem direct_width (program : CountingBitAdditive.Program) :
    DirectHybridBackendResources.width program = 20 * width program := by
  simp only [DirectHybridBackendResources.width, width, DenseHybridPrimeResources.inputWidth,
    DenseWholeCost.inputWidth, DenseAlgorithmParameters.width, programBounds, List.length_map]
  ring

theorem direct_factor (program : CountingBitAdditive.Program) :
    DirectHybridBackendResources.factor program ≤ factor program := by
  unfold DirectHybridBackendResources.factor factor
  rw [direct_width]
  rw [mul_pow]
  norm_num
  omega

theorem description_le (program : CountingBitAdditive.Program) :
    DirectClassicalCost.descriptionSize program ≤ width program := by
  simp only [DirectClassicalCost.descriptionSize, width, DenseHybridPrimeResources.inputWidth,
    DenseWholeCost.inputWidth, DenseAlgorithmParameters.width, programBounds, List.length_map]
  omega

theorem preparation_work (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridRun.preparation program S hS hSN).2 ≤
      (32 * DirectClassicalCost.descriptionSize program ^ 3 + 1) *
      (DenseAlgorithmDictionaryCost.prepareWithCost (chosenSplit program S hS hSN).leftKey
        (leftInputs (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize)).2 := by
  let c := choice program S hS hSN
  let key := fun l : CarryCore.LowDigits (radix program) c.index c.lowSize =>
    DirectClassicalCost.leftKeyWithCost program c.index c.bits l.val
  have h := CountedDictionaryCost.prepare_overhead key (16 * DirectClassicalCost.descriptionSize program ^ 3)
    (fun l => DirectClassicalCost.leftKey_work program c.index c.bits
      (chosen_bits_valid program S hS hSN) l.val) (leftInputs (radix program) c.index c.lowSize)
  have he : (fun l => (key l).1) = (chosenSplit program S hS hSN).leftKey := by
    funext l
    exact DirectClassicalCost.leftKey_output program c.index c.lowSize c.bits c.power
      (chosen_bits_valid program S hS hSN) l
  rw [he] at h
  have hn : 2 * (16 * DirectClassicalCost.descriptionSize program ^ 3) + 1 =
      32 * DirectClassicalCost.descriptionSize program ^ 3 + 1 := by ring
  rw [hn] at h
  exact h

theorem prime_overhead (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridPrime.prime program (primeExponent program S) S Δ).Overhead (factor program) := by
  apply HybridExecution.Execution.overhead_mono _ _ _ ?_
    (DenseHybridPrimeResources.generated_overhead program S Δ hS hSN)
  change 8589934592 * (width program : ℝ) ^ 3 ≤ _
  simp only [factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith [show (0 : ℝ) ≤ (width program : ℝ) ^ 3 by positivity]

theorem preprocess_work (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridRun.preprocessUse program S hS hSN).work ≤ 128 * width program ^ 3 *
      ((DenseAlgorithmDictionaryCost.prepareWithCost (chosenSplit program S hS hSN).leftKey
        (leftInputs (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize)).2 +
        (leftInputs (radix program) (choice program S hS hSN).index (choice program S hS hSN).lowSize).length) := by
  let c := choice program S hS hSN
  let xs := leftInputs (radix program) c.index c.lowSize
  let old := DenseAlgorithmDictionaryCost.prepareWithCost (chosenSplit program S hS hSN).leftKey xs
  have hlen : 1 ≤ xs.length := by
    have h := c.left_large
    rw [leftInputs_length]
    omega
  have hp := preparation_work program S hS hSN
  have hd := Nat.pow_le_pow_left (description_le program) 3
  have hW := width_pos program
  have hW3 := Nat.one_le_pow 3 _ hW
  have hW23 : width program ^ 2 ≤ width program ^ 3 := Nat.pow_le_pow_right hW (by decide)
  have hm : (programBounds program).length + 1 ≤ width program := by
    have h := description_le program
    unfold DirectClassicalCost.descriptionSize at h
    omega
  have hm2 := Nat.pow_le_pow_left hm 2
  have hSlog : S.log2 ≤ width program := by
    have hl := BinHybridBackendResources.log2_mono (hSN.le.trans (CountingResource.program_population_le program))
    rw [Nat.log2_two_pow] at hl
    unfold width DenseHybridPrimeResources.inputWidth DenseWholeCost.inputWidth DenseAlgorithmParameters.width
    omega
  have hchoice := ClassicalCompactChoice.chooseRun_cost (radix program) (radix_positive program) S hS
    (by simpa only [population_eq_card] using hSN)
  have hchoice' : (ClassicalCompactChoice.chooseRun (radix program) (radix_positive program) S hS
      (by simpa only [population_eq_card] using hSN)).cost ≤ 60 * width program ^ 3 * xs.length := by
    have hlin : width program ≤ width program ^ 2 := Nat.le_self_pow (by decide) _
    have hN := Nat.mul_le_mul_left (60 * width program ^ 3) hlen
    nlinarith only [hchoice, hm2, hSlog, hlin, hW23, hN, hW3]
  have he := CompactEnumerationCost.enumerate_work (radix program) c.index c.lowSize
  have hc := CompactEnumerationCost.collision_work (radix program) c.index c.lowSize
    (radix_positive program) c.withinDigit (preparation program S hS hSN).1.collision
  have hcN := Nat.mul_le_mul_left (2 * (programBounds program).length + 3) hlen
  have hlin : width program ≤ width program ^ 3 := Nat.le_self_pow (by decide) _
  have hs : 32 * DirectClassicalCost.descriptionSize program ^ 3 + 1 ≤ 33 * width program ^ 3 := by omega
  have hs' := Nat.mul_le_mul_right old.2 hs
  have he' : 9 * ((programBounds program).length + 1) ^ 2 * xs.length ≤ 9 * width program ^ 3 * xs.length := by
    exact Nat.mul_le_mul_right xs.length (by omega)
  have hc' : (2 * (programBounds program).length + 3) * xs.length ≤ 5 * width program ^ 3 * xs.length := by
    exact Nat.mul_le_mul_right xs.length (by omega)
  change (ClassicalCompactChoice.chooseRun (radix program) (radix_positive program) S hS
      (by simpa only [population_eq_card] using hSN)).cost +
      (CompactEnumerationCost.enumerateWithCost (radix program) c.index c.lowSize).2 +
      (preparation program S hS hSN).2 +
      (CompactEnumerationCost.collisionWithCost (radix program) c.index c.lowSize
        (radix_positive program) c.withinDigit (preparation program S hS hSN).1.collision).2 ≤ _
  nlinarith only [hp, hs', he, he', hc, hcN, hc', hchoice']

theorem run_overhead (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridRun.run program S Δ hS hSN).Overhead (factor program) := by
  let c := choice program S hS hSN
  letI : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight _ (radix_positive program) c.index c.lowSize⟩
  let D := chosenSplit program S hS hSN
  let xs := leftInputs (radix program) c.index c.lowSize
  let table := DenseAlgorithmDictionaryCost.prepareWithCost (fun l => D.leftKey l) xs
  have hlen : xs.length ≤ S := by rw [leftInputs_length]; exact c.left_le
  have hsize : table.1.data.size = xs.length := by
    rw [DenseAlgorithmDictionaryCost.prepare_output, SortedDictionary.prepare_size]
  have hN : table.1.data.size ≤ Fintype.card (InputBox program) := by rw [hsize]; exact hlen.trans hSN.le
  have hF : (1 : ℝ) ≤ factor program := by exact_mod_cast factor_pos program
  dsimp only [DenseHybridRun.run]
  apply HybridExecution.Execution.prepend_overhead
  · have hp := preprocess_work program S hS hSN
    have hW := Nat.one_le_pow 3 _ (width_pos program)
    have hs := DirectHybridBackendResources.setup_work program c.index c.lowSize c.bits c.power
      (chosen_bits_valid program S hS hSN) table.1
    have hleft : 128 * width program ^ 3 + DirectHybridBackendResources.factor program ≤ factor program := by
      unfold DirectHybridBackendResources.factor factor
      rw [direct_width]
      nlinarith
    have hleft' := Nat.mul_le_mul_right (table.2 + xs.length) hleft
    conv at hs => rhs; rw [hsize]
    have hsetup' := Nat.mul_le_mul_left (DirectHybridBackendResources.factor program)
      (show xs.length ≤ table.2 + xs.length by omega)
    have hb : (DenseHybridRun.preprocessUse program S hS hSN).work +
        (DirectHybridBackend.setupUse program c.index c.lowSize c.bits c.power
          (chosen_bits_valid program S hS hSN) table.1).work ≤
        factor program * (table.2 + xs.length) := by
      nlinarith only [hp, hs, hsetup', hleft']
    simpa only [Usage.work_thenUse, traceCount,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero] using
      (show (((DenseHybridRun.preprocessUse program S hS hSN).work +
        (DirectHybridBackend.setupUse program c.index c.lowSize c.bits c.power
          (chosen_bits_valid program S hS hSN) table.1).work : ℕ) : ℝ) ≤
        factor program * ((table.2 + xs.length : ℕ) : ℝ) by exact_mod_cast hb)
  · apply HybridExecution.Execution.retain_overhead
    split
    · apply HybridExecution.Execution.atom_overhead
      simp [Usage.work_empty, traceCount]
    · apply HybridExecution.Execution.followed_overhead
      · apply HybridExecution.Execution.repeated_overhead
        apply HybridExecution.Execution.overhead_mono _ (DirectHybridBackendResources.factor program : ℝ) _
          (by exact_mod_cast direct_factor program)
        exact DirectHybridBackendResources.direct_overhead program c.index c.lowSize c.bits c.power
          (chosen_bits_valid program S hS hSN) table.1 _ hN S Δ
      · exact prime_overhead program S Δ hS hSN

theorem run_workBound (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ) :
    (DenseHybridRun.run program S Δ hS hSN).WorkBound
      ((factor program : ℝ) * (4398046511104 * (DenseWholeCost.inputWidth program : ℝ) ^ 6 *
        DenseWholeCost.scale program S Δ)) := by
  apply HybridExecution.Execution.overhead_workBound _ _ _ (by positivity) (run_overhead program S Δ hS hSN)
  rw [DenseHybridRun.run_flow]
  exact DenseWholeCost.run_bounded program S Δ hS hSN hΔ hdense

end PESS.DenseHybridResources
