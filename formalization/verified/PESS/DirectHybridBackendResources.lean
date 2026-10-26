module

public import PESS.DirectHybridBackend

@[expose] public section

/-! Uniform same-history bounds for native direct search and one captured setup. -/

namespace PESS.DirectHybridBackendResources

open CarryCore CompactBoxSplit KernelDomain CountingBitAdditive CountingBitSplit CountingResource
open DirectHybridSearch DirectHybridResources DirectHybridBackend HybridExecution

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

def width (program : CountingBitAdditive.Program) : ℕ :=
  20 * ((programBounds program).length + programBits program + keyBits program + 20)

def factor (program : CountingBitAdditive.Program) : ℕ := 1048576 * width program ^ 3

theorem width_pos (program : CountingBitAdditive.Program) : 1 ≤ width program := by unfold width; omega

theorem description_le (program : CountingBitAdditive.Program) :
    DirectClassicalCost.descriptionSize program ≤ width program := by
  unfold DirectClassicalCost.descriptionSize width
  omega

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable [Nonempty (Right (radix program) i h)]
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

theorem searchBits_le : NativeSearchReflection.bits (InputBox program × Right (radix program) i h) ≤ width program := by
  have hp := DirectWordWidth.pair_population program i h 0
  rw [DirectWordWidth.scale, ← pow_mul] at hp
  have hl := CoreResourceExecution.log2_le_of_le_power _ _ ((Nat.sub_le _ 1).trans hp)
  unfold NativeSearchReflection.bits QuantumSourceCircuit.indexBits
  split_ifs
  · unfold width; omega
  · unfold DirectWordWidth.parameter at hl
    simp only [Nat.size_zero] at hl
    unfold width
    omega

theorem setup_work : (setupUse program i h k hh hk table).work ≤ factor program * table.data.size := by
  have hs := DirectClassicalCost.materialize_work program i h k hk table
  have hd := description_le program
  have hp := Nat.pow_le_pow_left hd 3
  have hh' : 32 * DirectClassicalCost.descriptionSize program ^ 3 ≤ factor program := by unfold factor; omega
  change (DirectClassicalCost.materialize program i h k table).2 ≤ _
  exact hs.trans (Nat.mul_le_mul_right table.data.size hh')

theorem query_work (hN : table.data.size ≤ Fintype.card (InputBox program)) (j : ℕ) :
    (queryUse program i h k hh hk table j).work ≤ factor program * ((2 * j + 1) * (table.data.size.log2 + 2)) := by
  let B := width program
  let X := InputBox program × Right (radix program) i h
  let d := code program i h k hh hk table
  let out := TableWordPhase.outputs (selected program i h k hh hk table)
  have hB : 1 ≤ B := width_pos program
  have hQ : querySize program i h table ≤ B := querySize_from_population program i h table hN
  have hQ3 := Nat.pow_le_pow_left hQ 3
  have hm : d.out ≤ 28 * B := (code_registers_le program i h k hh hk table).trans (Nat.mul_le_mul_left 28 hQ)
  have hw : DirectWordWidth.width program table.data.size ≤ B := by unfold querySize at hQ; omega
  have hs : d.code.steps ≤ 26 * B := (code_steps_le program i h k hh hk table).trans (Nat.mul_le_mul_left 26 hQ)
  have hc : (TableWordProgram.compile d.code).nativeEvents ≤ 65536 * B ^ 3 :=
    (forward_native_bound program i h k hh hk table).trans (Nat.mul_le_mul_left 65536 hQ3)
  have hv : TableWordQuantum.nativeEvents d.code out ≤ 131422 * B ^ 3 :=
    TableWordPhaseResources.computeEvents_polynomial d.code _ B hB hm hw hc
  have hp : DirectHybridResources.nativeEvents program i h k hh hk table ≤ 524288 * B ^ 3 :=
    (nativeEvents_bound program i h k hh hk table).trans (Nat.mul_le_mul_left 524288 hQ3)
  have hr : DirectHybridResources.tableReads program i h k hh hk table ≤ 104 * B :=
    (tableReads_bound program i h k hh hk table).trans (Nat.mul_le_mul_left 104 hQ)
  have hvr : TableWordQuantum.tableReads d.code out ≤ 52 * B := by
    have hh' := TableWordQuantum.tableReads_bound d.code out
    omega
  have hbits : NativeSearchReflection.bits X ≤ B := searchBits_le program i h
  have href := NativeSearchReflection.reflectionEvents_bound X
  have hlin : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  have hrefl : NativeSearchReflection.reflectionEvents X ≤ 330 * B ^ 3 := by omega
  have hprep : (NativeHadamard.circuit (NativeSearchReflection.bits X)).eventCost.card ≤ B ^ 3 := by
    rw [NativeHadamard.circuit_events]
    omega
  have hdesc : DirectClassicalCost.descriptionSize program ≤ B := description_le program
  have hd3 := Nat.pow_le_pow_left hdesc 3
  have hlog : table.data.size.log2 ≤ B := by unfold querySize at hQ; omega
  have hrecover : recoveryBudget program i h table ≤ 89 * B ^ 3 := by unfold recoveryBudget; omega
  have hpiter : j * (NativeSearchReflection.reflectionEvents X + DirectHybridResources.nativeEvents program i h k hh hk table) ≤
      j * (524618 * B ^ 3) := Nat.mul_le_mul_left j (by omega)
  have hriter : j * DirectHybridResources.tableReads program i h k hh hk table ≤ j * (104 * B ^ 3) :=
    Nat.mul_le_mul_left j (by omega)
  have hwork : (queryUse program i h k hh hk table j).work ≤ 1048576 * B ^ 3 * (j + 1) := by
    change recoveryBudget program i h table +
      ((NativeHadamard.circuit (NativeSearchReflection.bits X)).eventCost.card +
        j * (NativeSearchReflection.reflectionEvents X + DirectHybridResources.nativeEvents program i h k hh hk table) +
        TableWordQuantum.nativeEvents d.code out) +
      (j * DirectHybridResources.tableReads program i h k hh hk table + TableWordQuantum.tableReads d.code out) ≤ _
    nlinarith only [hprep, hpiter, hv, hriter, hvr, hrecover, hlin]
  have hj : j + 1 ≤ (2 * j + 1) * (table.data.size.log2 + 2) := by nlinarith
  exact hwork.trans (Nat.mul_le_mul_left (1048576 * B ^ 3) hj)

theorem direct_overhead
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (hN : table.data.size ≤ Fintype.card (InputBox program)) (S Δ : ℕ) :
    (direct program i h k hh hk table hmono S Δ).Overhead (factor program : ℝ) := by
  unfold direct
  apply HybridExecution.Execution.mixed_overhead
  intro ticket
  apply HybridExecution.Execution.atom_overhead
  have hq := query_work program i h k hh hk table hN ticket.val
  have hf : 1 ≤ factor program := by
    have hp := Nat.one_le_pow 3 _ (width_pos program)
    unfold factor
    omega
  let Q := DenseAlgorithmDirect.directCap (X := InputBox program) (R := Right (radix program) i h) S Δ
  have hc : Q.log2 + 1 ≤ factor program * (Q.log2 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have ht : (({classicalOps := Q.log2 + 1} : Usage).thenUse (queryUse program i h k hh hk table ticket.val)).work ≤
      factor program * (Q.log2 + 1 + (2 * ticket.val + 1) * (table.data.size.log2 + 2)) := by
    rw [Usage.work_thenUse]
    change Q.log2 + 1 + _ ≤ _
    rw [Nat.mul_add]
    exact Nat.add_le_add hc hq
  exact_mod_cast ht

def records : ℕ := 2 * (table.data.size * (table.data.size.log2 + 3) + 2) +
  table.data.size * ((programBounds program).length + 1)

theorem setup_space : (setupUse program i h k hh hk table).SpaceBound
    (32768 * width program ^ 3) (records program i h table) := by
  constructor
  · exact Nat.zero_le _
  · change 2 * (code program i h k hh hk table).code.capturedRecords + _ ≤ _
    rw [code_records]
    exact le_rfl

theorem query_space (hN : table.data.size ≤ Fintype.card (InputBox program)) (j : ℕ) :
    (queryUse program i h k hh hk table j).SpaceBound
      (32768 * width program ^ 3) (records program i h table) := by
  have hQ := querySize_from_population program i h table hN
  have hB := width_pos program
  have hlin : width program ≤ width program ^ 3 := Nat.le_self_pow (by decide) _
  have h3 := Nat.one_le_pow 3 _ hB
  have hbits := searchBits_le program i h
  have hs := NativeSearchReflection.activeBits_bound (InputBox program × Right (radix program) i h)
  constructor
  · apply max_le
    · omega
    · exact (DirectHybridResources.activeBits_bound program i h k hh hk table).trans
        (Nat.mul_le_mul_left 32768 (Nat.pow_le_pow_left hQ 3))
  · change 2 * (code program i h k hh hk table).code.capturedRecords + _ ≤ _
    rw [code_records]
    exact le_rfl

theorem direct_space
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (hN : table.data.size ≤ Fintype.card (InputBox program)) (S Δ : ℕ) :
    (direct program i h k hh hk table hmono S Δ).SpaceBound
      (32768 * width program ^ 3) (records program i h table) := by
  unfold direct
  apply HybridExecution.Execution.mixed_space
  intro ticket outcome
  change (Usage.thenUse _ (queryUse program i h k hh hk table ticket.val)).SpaceBound _ _
  apply Usage.thenUse_space
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact query_space program i h k hh hk table hN ticket.val

end PESS.DirectHybridBackendResources
