module

public import PESS.HybridBinSpace
public import PESS.DenseHybridResources

@[expose] public section

/-!
# One reused dense workspace, including captured native tables

Quantum workspace is the maximum of the actual native block workspaces.
Classical records include enclosing prime/counter/left tables, the sampled
trie, the captured predicates, and the counted constructor footprints.
Repetition reuses a trial slot; the repetition count does not multiply space.
-/

namespace PESS.DenseHybridSpace

open CountingBitAdditive CountingBox CountingBitSplit CompactBoxSplit
open DenseHybridResources DenseHybridPrime HybridExecution PrimeHashList DenseAlgorithmMixture

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def bits (program : CountingBitAdditive.Program) : ℕ := 1099511627776 * DenseHybridResources.width program ^ 3

def records (program : CountingBitAdditive.Program) (S : ℕ) : ℕ :=
  1152921504606846976 * S * DenseHybridResources.width program ^ 6

theorem power_cap (S U a : ℕ) (hU : 1 ≤ U) (ha : a ≤ 6) : S * U ^ a ≤ S * U ^ 6 :=
  Nat.mul_le_mul_left S (Nat.pow_le_pow_right hU ha)

theorem bin_records_bound {p : ℕ} (program : CountingBitAdditive.Program) (S U k : ℕ)
    (hS : 1 ≤ S) (hU : 1 ≤ U)
    (hd : FixedPredicateExecution.descriptionSize program ≤ U)
    (he : CountingResource.programBits program ≤ U)
    (hp : p ≤ 65536 * S * U ^ 2) (hk : k ≤ 65536 * S * U ^ 2)
    (hl : (2 * k).log2 + 1 ≤ 16 * U) :
    BinHybridSpace.records (p := p) program k ≤ 4294967296 * S * U ^ 6 := by
  have hd2 := Nat.pow_le_pow_left hd 2
  have hU2 := Nat.one_le_pow 2 U hU
  have hU6 := Nat.one_le_pow 6 U hU
  have hone2 : 1 ≤ S * U ^ 2 := Nat.mul_le_mul hS hU2
  have hone6 : 1 ≤ S * U ^ 6 := Nat.mul_le_mul hS hU6
  have hc : 80 * FixedPredicateExecution.descriptionSize program ^ 2 + 1 ≤ 81 * U ^ 2 := by omega
  have hbase : 12 * ((2 * k).log2 + 1) * (2 * k) ≤ 25165824 * S * U ^ 3 := by
    calc
      _ ≤ (12 * (16 * U)) * (2 * (65536 * S * U ^ 2)) := by gcongr
      _ = _ := by ring
  have hprod : (80 * FixedPredicateExecution.descriptionSize program ^ 2 + 1) *
      (12 * ((2 * k).log2 + 1) * (2 * k)) ≤ 2038431744 * S * U ^ 6 := by
    calc
      _ ≤ (81 * U ^ 2) * (25165824 * S * U ^ 3) := Nat.mul_le_mul hc hbase
      _ = 2038431744 * (S * U ^ 5) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2038431744 (power_cap S U 5 hU (by decide))
  have hk' : 4 * k ≤ 262144 * S * U ^ 6 := by
    have hh := power_cap S U 2 hU (by decide)
    nlinarith only [hk, hh]
  have hstate : 2 * p + 1 ≤ 131073 * S * U ^ 2 := by nlinarith only [hp, hone2]
  have hcounter : (3 * CountingResource.programBits program + 1) * (2 * p + 1) ≤ 524292 * S * U ^ 6 := by
    calc
      _ ≤ (4 * U) * (131073 * S * U ^ 2) := Nat.mul_le_mul (by omega) hstate
      _ = 524292 * (S * U ^ 3) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 524292 (power_cap S U 3 hU (by decide))
  have hlog := BinHybridBackendResources.log2_mono (show k ≤ 2 * k by omega)
  have hkfield : k * (k.log2 + 2) ≤ 1114112 * S * U ^ 6 := by
    calc
      _ ≤ (65536 * S * U ^ 2) * (17 * U) := Nat.mul_le_mul hk (by omega)
      _ = 1114112 * (S * U ^ 3) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 1114112 (power_cap S U 3 hU (by decide))
  unfold BinHybridSpace.records
  nlinarith only [hprod, hk', hcounter, hkfield, hone6]

theorem old_width_le (program : CountingBitAdditive.Program) : DenseWholeCost.inputWidth program ≤ DenseHybridResources.width program :=
  Nat.le_add_right _ _

theorem descriptor_le (program : CountingBitAdditive.Program) : FixedPredicateExecution.descriptionSize program ≤ DenseHybridResources.width program := by
  unfold FixedPredicateExecution.descriptionSize DenseHybridResources.width DenseHybridPrimeResources.inputWidth
    DenseWholeCost.inputWidth DenseAlgorithmParameters.width
  omega

theorem bitlength_le (program : CountingBitAdditive.Program) : CountingResource.programBits program ≤ DenseHybridResources.width program := by
  unfold DenseHybridResources.width DenseHybridPrimeResources.inputWidth DenseWholeCost.inputWidth DenseAlgorithmParameters.width
  omega

theorem generated_range (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    primeRange (primeExponent program S) ≤ 65536 * S * DenseHybridResources.width program ^ 2 := by
  have h := DenseAlgorithmParameters.generated_range_le S (keyBits program) (CountingResource.programBits program)
    (by omega) (by unfold keyBits; omega) (hSN.le.trans (CountingResource.program_population_le program))
  have hp := Nat.pow_le_pow_left (old_width_le program) 2
  exact h.trans (by change 64 * S * DenseWholeCost.inputWidth program ^ 2 ≤ _; nlinarith)

theorem generated_samples (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    sampleSize (primeExponent program S) ≤ 65536 * S * DenseHybridResources.width program ^ 2 := by
  have h := DenseAlgorithmParameters.generated_samples_le S (keyBits program) (CountingResource.programBits program)
    (by omega) (by unfold keyBits; omega) (hSN.le.trans (CountingResource.program_population_le program))
  exact h.trans (Nat.mul_le_mul_left (65536 * S) (Nat.pow_le_pow_left (old_width_le program) 2))

theorem generated_log (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (2 * sampleSize (primeExponent program S)).log2 + 1 ≤ 16 * DenseHybridResources.width program := by
  have hj := DenseAlgorithmParameters.prime_exponent_le S (keyBits program) (CountingResource.programBits program)
    (by omega) (hSN.le.trans (CountingResource.program_population_le program))
  have hs := PrimeHashList.size_le_self (primeExponent program S + 1)
  rw [DenseAlgorithmParameters.sampleSize_power_two]
  have hpow : 2 * 2 ^ (rangeExponent (primeExponent program S) + 10) =
      2 ^ (rangeExponent (primeExponent program S) + 11) := by
    calc
      _ = 2 ^ (rangeExponent (primeExponent program S) + 10) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((rangeExponent (primeExponent program S) + 10) + 1) := (pow_succ _ _).symm
      _ = _ := by congr 1
  rw [hpow, Nat.log2_two_pow]
  unfold rangeExponent primeExponent DenseHybridResources.width DenseHybridPrimeResources.inputWidth
    DenseWholeCost.inputWidth DenseAlgorithmParameters.width at *
  omega

theorem residueBody_space {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (InputBox program))
    (hp : p ≤ primeRange (primeExponent program S)) (r : ZMod p) (B num den : ℕ) :
    (residueBody program r (sampleSize (primeExponent program S)) B num den).SpaceBound
      (bits program) (8589934592 * S * DenseHybridResources.width program ^ 6) := by
  let C := certified program r
  let k := sampleSize (primeExponent program S)
  have hb := BinHybridSpace.run_space program C k B num den
  have hU := width_pos program
  have hwidth : BinHybridBackendResources.width program C k ≤ 16 * DenseHybridResources.width program := by
    have h1 := DenseHybridPrimeResources.bin_width program (primeExponent program S) hp C
    have h2 := DenseHybridPrimeResources.generated_width program S hS hSN
    change DenseHybridPrimeResources.width program (primeExponent program S) ≤ 2 * DenseHybridResources.width program at h2
    dsimp only [k]
    nlinarith
  have hbit : BinHybridSpace.bits program C k ≤ bits program := by
    have hh := Nat.pow_le_pow_left hwidth 3
    unfold BinHybridSpace.bits bits
    rw [mul_pow] at hh
    norm_num at hh
    omega
  have hrec := bin_records_bound (p := p) program S (DenseHybridResources.width program) k hS hU
    (descriptor_le program) (bitlength_le program)
    (hp.trans (generated_range program S hS hSN)) (generated_samples program S hS hSN)
    (generated_log program S hS hSN)
  have hdim := DenseAlgorithmRankExecution.dimensionBits_le C.table.size
    (CountingEncoding.bitLength C.table.digits) (BinWordDecoder.prepared_size_bound C)
  rw [BinWordKey.table_bits program C] at hdim
  have hell := bitlength_le program
  have hsample := generated_samples program S hS hSN
  have hsamplemem : k * (DenseAlgorithmRankExecution.dimensionBits C.ranked.size + 4) ≤
      393216 * S * DenseHybridResources.width program ^ 6 := by
    calc
      _ ≤ (65536 * S * DenseHybridResources.width program ^ 2) * (6 * DenseHybridResources.width program) :=
        Nat.mul_le_mul hsample (by change DenseAlgorithmRankExecution.dimensionBits C.table.size + 4 ≤ _; omega)
      _ = 393216 * (S * DenseHybridResources.width program ^ 3) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 393216 (power_cap S (DenseHybridResources.width program) 3 hU (by decide))
  have hs : k * (DenseAlgorithmRankExecution.dimensionBits C.ranked.size + 4) +
      BinHybridSpace.records (p := p) program k ≤ 8589934592 * S * DenseHybridResources.width program ^ 6 := by nlinarith only [hrec, hsamplemem]
  exact HybridExecution.Execution.space_mono _ hb hbit hs

theorem counter_space {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) (S : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (InputBox program))
    (hp : p ≤ primeRange (primeExponent program S)) (r : ZMod p) :
    LiveTableResources.counterRecords (certified program r).table ≤ 131073 * S * DenseHybridResources.width program ^ 6 := by
  have hp' := hp.trans (generated_range program S hS hSN)
  have he := bitlength_le program
  have hU := width_pos program
  have hh : CountingResource.programBits program * (2 * p) ≤ 131072 * S * DenseHybridResources.width program ^ 6 := by
    calc
      _ ≤ DenseHybridResources.width program * (2 * (65536 * S * DenseHybridResources.width program ^ 2)) := by gcongr
      _ = 131072 * (S * DenseHybridResources.width program ^ 3) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 131072 (power_cap S (DenseHybridResources.width program) 3 hU (by decide))
  have hone : 1 ≤ S * DenseHybridResources.width program ^ 6 := Nat.mul_le_mul hS (Nat.one_le_pow 6 _ hU)
  rw [(certified program r).table_eq, LiveTableResources.prepared_counterRecords,
    CountingRankerCost.reduced_bitLength]
  nlinarith only [hh, hone]

theorem selectedPrime_space (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (z : Choice (primeExponent program S))
    (p : ℕ) (hpEq : p = primeAt (primeExponent program S) z.1) :
    (selectedPrime program (primeExponent program S) S Δ z p hpEq).SpaceBound
      (bits program) (17179869184 * S * DenseHybridResources.width program ^ 6) := by
  have hp := primeList_spec _ p (hpEq ▸ primeAt_mem _ z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  dsimp only [selectedPrime]
  apply HybridExecution.Execution.prepend_space_first
  · exact HybridBinExecution.classicalUse_space _ _ _
  · split_ifs with ht
    · have hb := residueBody_space program S Δ hS hSN hp.2 (z.2.val : ZMod p)
        (DenseAlgorithmMixture.searchBound (Fintype.card (InputBox program)) S)
        (DenseAlgorithmMixture.numerator S Δ) (Fintype.card (InputBox program))
      have hr := HybridExecution.Execution.retain_space _
        (LiveTableResources.counterRecords (certified program (z.2.val : ZMod p)).table) _ _
        hb
      apply HybridExecution.Execution.space_mono _ hr (le_refl _)
      have hc := counter_space program S hS hSN hp.2 (z.2.val : ZMod p)
      nlinarith only [hc]
    · intro h
      exact Usage.empty_space _ _

theorem prime_space (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridPrime.prime program (primeExponent program S) S Δ).SpaceBound
      (bits program) (1099511627776 * S * DenseHybridResources.width program ^ 6) := by
  let j := primeExponent program S
  let c := PrimeHashCost.tableWithCost j
  have ha : (primeAttempt program j S Δ c.1 (PrimeHashCost.table_output j)).SpaceBound
      (bits program) (17179869184 * S * DenseHybridResources.width program ^ 6) := by
    apply HybridExecution.Execution.prepend_space_first
    · exact HybridBinExecution.classicalUse_space _ _ _
    · apply HybridExecution.Execution.mixed_space
      intro z
      exact selectedPrime_space program S Δ hS hSN z _ _
  have hr := HybridExecution.Execution.retain_space _ c.1.size _ _
    (HybridExecution.Execution.repeated_space _ (repetitions j S) _ _ ha)
  have hp : c.1.size ≤ 65536 * S * DenseHybridResources.width program ^ 6 := by
    rw [show c.1 = primeTable j from PrimeHashCost.table_output j]
    have h := (LiveTableResources.prime_vector_le_range j).trans (generated_range program S hS hSN)
    exact h.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 65536 (power_cap S (DenseHybridResources.width program) 2 (width_pos program) (by decide)))
  have hbody : (((primeAttempt program j S Δ c.1 (PrimeHashCost.table_output j)).repeated (repetitions j S)).retain c.1.size).SpaceBound
      (bits program) (1099511627776 * S * DenseHybridResources.width program ^ 6) := by
    exact HybridExecution.Execution.space_mono _ hr (le_refl _)
      (by nlinarith only [hp, Nat.zero_le (S * DenseHybridResources.width program ^ 6)])
  apply HybridExecution.Execution.prepend_space_first _ _ _ _ _ ?_ hbody
  constructor
  · exact Nat.zero_le _
  · have h := LiveTableResources.generated_sieveRecords S (keyBits program) (CountingResource.programBits program)
      (by omega) (by unfold keyBits; omega) (hSN.le.trans (CountingResource.program_population_le program))
    have hw := Nat.pow_le_pow_left (old_width_le program) 3
    have hpow := power_cap S (DenseHybridResources.width program) 3 (width_pos program) (by decide)
    change LiveTableResources.sieveRecords j ≤ _
    change LiveTableResources.sieveRecords j ≤ 1344 * S * DenseWholeCost.inputWidth program ^ 3 at h
    nlinarith only [h, Nat.mul_le_mul_left (1344 * S) hw, hpow]

theorem preprocess_records (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridRun.preprocessUse program S hS hSN).retainedRecords ≤
      512 * S * DenseHybridResources.width program ^ 6 := by
  let U := DenseHybridResources.width program
  let c := choice program S hS hSN
  let xs := leftInputs (radix program) c.index c.lowSize
  let old := DenseAlgorithmDictionaryCost.prepareWithCost (chosenSplit program S hS hSN).leftKey xs
  have hn : xs.length ≤ S := by rw [leftInputs_length]; exact c.left_le
  have hlog : xs.length.log2 ≤ CountingResource.programBits program := by
    have h := BinHybridBackendResources.log2_mono (hn.trans (hSN.le.trans (CountingResource.program_population_le program)))
    simpa only [Nat.log2_two_pow] using h
  have he := bitlength_le program
  have hU := width_pos program
  have hU3 := Nat.one_le_pow 3 U hU
  have hd := Nat.pow_le_pow_left (description_le program) 3
  change DirectClassicalCost.descriptionSize program ^ 3 ≤ U ^ 3 at hd
  have hsort := DenseAlgorithmDictionaryCost.prepare_work (chosenSplit program S hS hSN).leftKey xs
  have hsort' : old.2 ≤ 14 * S * U := by
    apply hsort.trans
    calc
      _ ≤ 7 * (2 * U) * S := by gcongr; omega
      _ = _ := by ring
  have hp := DenseHybridResources.preparation_work program S hS hSN
  have hprep : (DenseHybridRun.preparation program S hS hSN).2 ≤ 462 * S * U ^ 6 := by
    calc
      _ ≤ (32 * DirectClassicalCost.descriptionSize program ^ 3 + 1) * old.2 := hp
      _ ≤ (33 * U ^ 3) * (14 * S * U) := Nat.mul_le_mul (by omega) hsort'
      _ = 462 * (S * U ^ 4) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 462 (power_cap S U 4 hU (by decide))
  have hm : (programBounds program).length + 1 ≤ U := by
    have hh := description_le program
    unfold DirectClassicalCost.descriptionSize at hh
    omega
  have henum := CompactEnumerationCost.enumerate_work (radix program) c.index c.lowSize
  have henum' : (CompactEnumerationCost.enumerateWithCost (radix program) c.index c.lowSize).2 ≤ 9 * S * U ^ 6 := by
    calc
      _ ≤ 9 * ((programBounds program).length + 1) ^ 2 * xs.length := henum
      _ ≤ 9 * U ^ 2 * S := by gcongr
      _ = 9 * (S * U ^ 2) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 9 (power_cap S U 2 hU (by decide))
  have hcoords : xs.length * ((programBounds program).length + 1) ≤ S * U ^ 6 := by
    exact (Nat.mul_le_mul hn hm).trans (by simpa only [pow_one] using power_cap S U 1 hU (by decide))
  have hchoice : 10 * ((programBounds program).length + 1) ≤ 10 * S * U ^ 6 := by
    have hh := power_cap S U 1 hU (by decide)
    have hs := Nat.mul_le_mul_right U hS
    simp only [pow_one, one_mul] at hh hs
    nlinarith only [hm, hh, hs]
  change 10 * ((programBounds program).length + 1) +
      (CompactEnumerationCost.enumerateWithCost (radix program) c.index c.lowSize).2 +
      (DenseHybridRun.preparation program S hS hSN).2 +
      (CompactEnumerationCost.enumerateWithCost (radix program) c.index c.lowSize).1.length *
        ((programBounds program).length + 1) ≤ _
  rw [CompactEnumerationCost.enumerate_output]
  change _ ≤ 512 * S * U ^ 6
  nlinarith only [hprep, henum', hcoords, hchoice]

theorem direct_records (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program))
    (i : Dim program) (h : ℕ)
    (table : SortedDictionary.Prepared (CarryCore.LowDigits (radix program) i h))
    (ht : table.data.size ≤ S) :
    DirectHybridBackendResources.records program i h table ≤
      64 * S * DenseHybridResources.width program ^ 6 := by
  let U := DenseHybridResources.width program
  have hU := width_pos program
  have hm : (programBounds program).length + 1 ≤ U := by
    have hh := description_le program
    unfold DirectClassicalCost.descriptionSize at hh
    omega
  have hlog : table.data.size.log2 ≤ U := by
    have hl := BinHybridBackendResources.log2_mono (ht.trans (hSN.le.trans (CountingResource.program_population_le program)))
    rw [Nat.log2_two_pow] at hl
    exact hl.trans (bitlength_le program)
  have hkey : table.data.size * (table.data.size.log2 + 3) ≤ 4 * S * U ^ 6 := by
    calc
      _ ≤ S * (4 * U) := Nat.mul_le_mul ht (by omega)
      _ = 4 * (S * U ^ 1) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (power_cap S U 1 hU (by decide))
  have hcoord : table.data.size * ((programBounds program).length + 1) ≤ S * U ^ 6 :=
    (Nat.mul_le_mul ht hm).trans (by simpa only [pow_one] using power_cap S U 1 hU (by decide))
  have hone : 1 ≤ S * U ^ 6 := Nat.mul_le_mul hS (Nat.one_le_pow 6 U hU)
  unfold DirectHybridBackendResources.records
  change _ ≤ 64 * S * U ^ 6
  nlinarith only [hkey, hcoord, hone]

theorem direct_bits (program : CountingBitAdditive.Program) :
    32768 * DirectHybridBackendResources.width program ^ 3 ≤ bits program := by
  rw [DenseHybridResources.direct_width, mul_pow]
  unfold bits
  norm_num
  omega

/-- Every history uses polynomially many live quantum bits and at most
S times a fixed input polynomial in classical records. -/
theorem run_space (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (DenseHybridRun.run program S Δ hS hSN).SpaceBound (bits program) (records program S) := by
  let U := DenseHybridResources.width program
  let c := choice program S hS hSN
  letI : Nonempty (Right (radix program) c.index c.lowSize) :=
    ⟨zeroRight _ (radix_positive program) c.index c.lowSize⟩
  let D := chosenSplit program S hS hSN
  let xs := leftInputs (radix program) c.index c.lowSize
  let table := DenseAlgorithmDictionaryCost.prepareWithCost D.leftKey xs
  let setup := DirectHybridBackend.setupUse program c.index c.lowSize c.bits c.power
    (chosen_bits_valid program S hS hSN) table.1
  have hN : table.1.data.size ≤ S := by
    rw [DenseAlgorithmDictionaryCost.prepare_output, SortedDictionary.prepare_size, leftInputs_length]
    exact c.left_le
  have hM := hN.trans hSN.le
  have hrec := direct_records program S hS hSN c.index c.lowSize table.1 hN
  change DirectHybridBackendResources.records program c.index c.lowSize table.1 ≤ 64 * S * U ^ 6 at hrec
  have hbits := direct_bits program
  have hs := DirectHybridBackendResources.setup_space program c.index c.lowSize c.bits c.power
    (chosen_bits_valid program S hS hSN) table.1
  have hsetup : setup.SpaceBound (bits program) (64 * S * U ^ 6) :=
    ⟨hs.1.trans hbits, hs.2.trans hrec⟩
  have hp := preprocess_records program S hS hSN
  change (DenseHybridRun.preprocessUse program S hS hSN).retainedRecords ≤ 512 * S * U ^ 6 at hp
  have hU := width_pos program
  have hSN6 : S ≤ S * U ^ 6 := by simpa using Nat.mul_le_mul_left S (Nat.one_le_pow 6 U hU)
  have hretain : table.1.data.size + setup.retainedRecords ≤ 65 * S * U ^ 6 := by nlinarith only [hN, hsetup.2, hSN6]
  dsimp only [DenseHybridRun.run]
  apply HybridExecution.Execution.prepend_space_first
  · apply Usage.thenUse_space
    · constructor
      · exact Nat.zero_le _
      · change _ ≤ records program S
        unfold records
        change _ ≤ 1152921504606846976 * S * U ^ 6
        nlinarith only [hp]
    · exact ⟨hsetup.1, hsetup.2.trans (by unfold records; change 64 * S * U ^ 6 ≤ 1152921504606846976 * S * U ^ 6; nlinarith)⟩
  · apply HybridExecution.Execution.space_mono _ ?_ (le_refl (bits program))
      (show table.1.data.size + setup.retainedRecords + 1099511627776 * S * U ^ 6 ≤ records program S by
        unfold records
        change _ ≤ 1152921504606846976 * S * U ^ 6
        nlinarith only [hretain])
    apply HybridExecution.Execution.retain_space
    split
    · exact HybridExecution.Execution.atom_space _ _ _ _ _ (Usage.empty_space _ _)
    · apply HybridExecution.Execution.followed_space
      · apply HybridExecution.Execution.repeated_space
        apply HybridExecution.Execution.space_mono _ ?_ hbits
          (show DirectHybridBackendResources.records program c.index c.lowSize table.1 ≤
              1099511627776 * S * U ^ 6 by nlinarith only [hrec])
        exact DirectHybridBackendResources.direct_space program c.index c.lowSize c.bits c.power
          (chosen_bits_valid program S hS hSN) table.1 _ hM S Δ
      · exact prime_space program S Δ hS hSN

end PESS.DenseHybridSpace
