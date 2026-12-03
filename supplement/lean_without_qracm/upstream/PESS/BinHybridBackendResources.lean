module

public import PESS.BinHybridBackend

@[expose] public section

/-!
# Same-history polynomial expansion for the concrete native bin backend

Every dictionary in the sampling branch has at most k records. Its actual
native programs, coherent reads, one validation computation, and costed
classical recovery are bounded uniformly by a polynomial in the retained
descriptor's bit widths. The resulting inequality multiplies the exact
macro count of that very history, rather than a separately sampled run.
-/

namespace PESS.BinHybridBackendResources

open CountingBitAdditive CountingBox SortedDictionary HybridExecution
open BinHybridBackend

set_option maxHeartbeats 3500000
set_option maxRecDepth 3000

theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a; simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le ha).trans h)

variable {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def width (k : ℕ) : ℕ := BinWordKey.width program C + CountingResource.programBits program +
  2 * k.log2 + FixedPredicateExecution.descriptionSize program + 30

theorem width_pos (k : ℕ) : 1 ≤ width program C k := by unfold width; omega

theorem description_le (k : ℕ) : FixedPredicateExecution.descriptionSize program ≤ width program C k := by
  unfold width
  omega

theorem querySize_le (k : ℕ) (table : Prepared C.ranked.Rank) (ht : table.data.size ≤ k) :
    BinWordPredicateResources.querySize program C table ≤ width program C k := by
  have hl := log2_mono ht
  unfold BinWordPredicateResources.querySize BinWordPredicate.width width
  omega

theorem searchBits_le (k : ℕ) : NativeSearchReflection.bits C.ranked.Rank ≤ width program C k := by
  have hx : QuantumSourceCircuit.indexBits (QuantumPaddedExecution.sourceDimension C.table.size) =
      DenseAlgorithmRankExecution.dimensionBits C.table.size := by
    apply (Nat.pow_right_inj (by decide : 1 < (2 : ℕ))).mp
    rw [QuantumSourceCircuit.indexBits_dimension, BinHybridSearch.sourceDimension_idempotent,
      DenseAlgorithmRankExecution.dimension_eq]
  have hb := DenseAlgorithmRankExecution.dimensionBits_le C.table.size
    (CountingEncoding.bitLength C.table.digits) (BinWordDecoder.prepared_size_bound C)
  rw [BinWordKey.table_bits program C] at hb
  change QuantumSourceCircuit.indexBits (Fintype.card C.ranked.Rank) + 2 ≤ _
  have hc : Fintype.card C.ranked.Rank = QuantumPaddedExecution.sourceDimension C.table.size := Fintype.card_fin _
  rw [hc, hx]
  unfold width BinWordKey.width BinWordDecoder.width
  omega

def factor (k : ℕ) : ℕ := 1048576 * width program C k ^ 3

theorem setup_work (k : ℕ) (table : Prepared C.ranked.Rank) :
    (setupUse program C table).work ≤ factor program C k * table.data.size := by
  have h := FixedPredicateExecution.materialize_work program C table
  have hd := description_le program C k
  have hB := width_pos program C k
  have hp := Nat.pow_le_pow_left hd 2
  have h23 : width program C k ^ 2 ≤ width program C k ^ 3 := by
    have h := Nat.mul_le_mul_left (width program C k ^ 2) hB
    nlinarith
  have h3 : 1 ≤ width program C k ^ 3 := Nat.one_le_pow 3 _ hB
  have hf : 40 * FixedPredicateExecution.descriptionSize program ^ 2 + 1 ≤ factor program C k := by
    unfold factor
    nlinarith
  change (FixedPredicateExecution.materialize program C table).2 ≤ _
  exact h.trans ((Nat.mul_le_mul_left table.data.size hf).trans_eq (Nat.mul_comm _ _))

theorem query_work (k : ℕ) (table : Prepared C.ranked.Rank) (ht : table.data.size ≤ k) (j : ℕ) :
    (queryUse program C table j).work ≤
      factor program C k * ((2 * j + 1) * (table.data.size.log2 + 2)) := by
  let B := width program C k
  let captured := FixedPredicateExecution.capture program C table
  let d := BinWordPredicate.code program C table captured
  let out := TableWordPhase.outputs (BinHybridSearch.selected program C table captured)
  have hB : 1 ≤ B := width_pos program C k
  have hQ : BinWordPredicateResources.querySize program C table ≤ B := querySize_le program C k table ht
  have hQ3 := Nat.pow_le_pow_left hQ 3
  have hm : d.out ≤ 28 * B := (BinWordPredicateResources.code_registers_le program C table captured).trans
    (Nat.mul_le_mul_left 28 hQ)
  have hw : BinWordPredicate.width program C table ≤ B := by
    have h := hQ
    unfold BinWordPredicateResources.querySize at h
    omega
  have hs : d.code.steps ≤ 26 * B := (BinWordPredicateResources.code_steps_le program C table captured).trans
    (Nat.mul_le_mul_left 26 hQ)
  have hcompile : (TableWordProgram.compile d.code).nativeEvents ≤ 65536 * B ^ 3 :=
    (BinWordPredicateResources.nativeEvents_bound program C table captured).trans (Nat.mul_le_mul_left 65536 hQ3)
  have hvalidation : TableWordQuantum.nativeEvents d.code out ≤ 131422 * B ^ 3 :=
    TableWordPhaseResources.computeEvents_polynomial d.code _ B hB hm hw hcompile
  have hphase : BinHybridResources.nativeEvents program C table captured ≤ 524288 * B ^ 3 :=
    (BinHybridResources.nativeEvents_bound program C table captured).trans (Nat.mul_le_mul_left 524288 hQ3)
  have hread : BinHybridResources.tableReads program C table captured ≤ 104 * B :=
    (BinHybridResources.tableReads_bound program C table captured).trans (Nat.mul_le_mul_left 104 hQ)
  have hvread : TableWordQuantum.tableReads d.code out ≤ 52 * B := by
    have h := TableWordQuantum.tableReads_bound d.code out
    omega
  have hbits : NativeSearchReflection.bits C.ranked.Rank ≤ B := searchBits_le program C k
  have href := NativeSearchReflection.reflectionEvents_bound C.ranked.Rank
  have hlin : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
  have h23 : B ^ 2 ≤ B ^ 3 := by
    have h := Nat.mul_le_mul_left (B ^ 2) hB
    nlinarith
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  have hrefl : NativeSearchReflection.reflectionEvents C.ranked.Rank ≤ 330 * B ^ 3 := by omega
  have hpreparation : (NativeHadamard.circuit (NativeSearchReflection.bits C.ranked.Rank)).eventCost.card ≤ B ^ 3 := by
    rw [NativeHadamard.circuit_events]
    omega
  have hdesc : FixedPredicateExecution.descriptionSize program ≤ B := description_le program C k
  have hd2 := Nat.pow_le_pow_left hdesc 2
  have hlog : table.data.size.log2 ≤ B := by
    have hl := log2_mono ht
    dsimp [B, width]
    omega
  have hrecover : recoveryBudget program C table ≤ 122 * B ^ 3 := by
    unfold recoveryBudget
    nlinarith
  have hpiter : j * (NativeSearchReflection.reflectionEvents C.ranked.Rank +
      BinHybridResources.nativeEvents program C table captured) ≤ j * (524618 * B ^ 3) :=
    Nat.mul_le_mul_left j (by omega)
  have hriter : j * BinHybridResources.tableReads program C table captured ≤ j * (104 * B ^ 3) :=
    Nat.mul_le_mul_left j (by omega)
  have hwork : (queryUse program C table j).work ≤ 1048576 * B ^ 3 * (j + 1) := by
    change recoveryBudget program C table +
      ((NativeHadamard.circuit (NativeSearchReflection.bits C.ranked.Rank)).eventCost.card +
        j * (NativeSearchReflection.reflectionEvents C.ranked.Rank + BinHybridResources.nativeEvents program C table captured) +
        TableWordQuantum.nativeEvents d.code out) +
      (j * BinHybridResources.tableReads program C table captured + TableWordQuantum.tableReads d.code out) ≤ _
    nlinarith only [hpreparation, hpiter, hvalidation, hriter, hvread, hrecover, hlin]
  have hj : j + 1 ≤ (2 * j + 1) * (table.data.size.log2 + 2) := by nlinarith
  exact hwork.trans (Nat.mul_le_mul_left (1048576 * B ^ 3) hj)

/-- Actual comparator expansion, captured-key construction, and a final
rank-pair decode envelope are absorbed by the same polynomial factor. -/
theorem preparation_setup_work (k : ℕ) (xs : List C.ranked.Rank) :
    (HybridBinExecution.preparationUse (backend program C) xs).work +
      ((backend program C).setupUse (HybridBinExecution.macroPrepare (backend program C) xs).1).work ≤
        factor program C k * (HybridBinExecution.macroPrepare (backend program C) xs).2 := by
  let old := HybridBinExecution.macroPrepare (backend program C) xs
  have hn : xs.length ≤ old.2 := by
    dsimp only [old, HybridBinExecution.macroPrepare, DenseAlgorithmDictionaryCost.prepareWithCost]
    rw [SortCost.sort_length, SortCost.sort_length]
    omega
  have hs : old.1.data.size = xs.length := by
    dsimp only [old, HybridBinExecution.macroPrepare]
    rw [DenseAlgorithmDictionaryCost.prepare_output, SortedDictionary.prepare_size, SortCost.sort_length]
  have hp := HybridBinExecution.prepare_overhead (backend program C)
    (40 * FixedPredicateExecution.descriptionSize program ^ 2) (FixedPredicateExecution.rankKey_work program C) xs
  have hm := FixedPredicateExecution.materialize_work program C old.1
  conv at hm => rhs; rw [hs]
  have hd := Nat.pow_le_pow_left (description_le program C k) 2
  have hB := width_pos program C k
  have h23 : width program C k ^ 2 ≤ width program C k ^ 3 := Nat.pow_le_pow_right hB (by decide)
  have h3 : 1 ≤ width program C k ^ 3 := Nat.one_le_pow 3 _ hB
  have hf : 170 * FixedPredicateExecution.descriptionSize program ^ 2 + 2 ≤ factor program C k := by
    unfold factor
    omega
  have hn' := Nat.mul_le_mul_left (90 * FixedPredicateExecution.descriptionSize program ^ 2 + 1) hn
  have hf' := Nat.mul_le_mul_right old.2 hf
  change (HybridBinExecution.prepareWithCost (backend program C) xs).2 +
      50 * FixedPredicateExecution.descriptionSize program ^ 2 * xs.length +
      (FixedPredicateExecution.materialize program C old.1).2 ≤ _
  nlinarith only [hp, hm, hn', hf']

/-- Every complete native bin history is charged against its own exact
classical/sample/search macro history, including invalid or failed trials. -/
theorem rankRun_overhead (k B num den : ℕ) :
    (rankRun program C k B num den).Overhead ((factor program C k : ℝ) + 2) := by
  apply HybridBinExecution.castRun_overhead _ _ (backend program C) _ (by positivity)
  · intro xs ht
    exact_mod_cast preparation_setup_work program C k xs
  · intro xs ht
    have h := preparation_setup_work program C k xs
    have hu : (HybridBinExecution.preparationUse (backend program C) xs).work ≤
        factor program C k * (HybridBinExecution.macroPrepare (backend program C) xs).2 := by omega
    exact_mod_cast hu
  · intro table ht j
    exact_mod_cast query_work program C k table ht j

theorem run_overhead (k B num den : ℕ) :
    (BinHybridBackend.run program C k B num den).Overhead ((factor program C k : ℝ) + 2) :=
  HybridExecution.Execution.mapped_overhead _ _ _ (rankRun_overhead program C k B num den)

theorem run_workBound (k B num den : ℕ) :
    (BinHybridBackend.run program C k B num den).WorkBound
      (((factor program C k : ℝ) + 2) *
        DenseAlgorithmBinPhysical.binBudget (DenseAlgorithmRankExecution.dimensionBits C.table.size)
          k (SearchBudget.rationalCap B num den)) := by
  apply HybridExecution.Execution.overhead_workBound _ _ _ (by positivity)
    (run_overhead program C k B num den)
  rw [BinHybridBackend.run_flow]
  exact DenseAlgorithmRankExecution.run_bounded C.ranked (FixedPredicateExecution.signedKey program) k B num den

end PESS.BinHybridBackendResources
