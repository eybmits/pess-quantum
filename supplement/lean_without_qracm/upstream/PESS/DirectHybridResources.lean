module

public import PESS.DirectHybridSearch
public import PESS.TableWordPhaseResources

@[expose] public section

/-! Literal resource counters for the complete dense direct predicate phase. -/

namespace PESS.DirectHybridResources

open CarryCore CompactBoxSplit CountingBitAdditive CountingBitSplit CountingResource
open DirectBitRank DirectBitBounds DirectHybridSearch TableWordProgram

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable [Nonempty (Right (radix program) i h)]
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

def querySize : ℕ := DirectWordWidth.width program table.data.size + programBits program +
  (programBounds program).length + table.data.size.log2 + 20

theorem querySize_pos : 1 ≤ querySize program i h table := by unfold querySize; omega

theorem code_steps_le : (code program i h k hh hk table).code.steps ≤ 26 * querySize program i h table := by
  rw [code, DirectWordProgram.code_steps]
  simp only [DirectWordSemantics.data, fullTerms_length, rankItems, List.length_ofFn]
  have hr := rightTerms_length program i h k
  unfold querySize
  omega

theorem code_registers_le : (code program i h k hh hk table).out ≤ 28 * querySize program i h table := by
  have he := (code program i h k hh hk table).code.registers_eq
  have hs := code_steps_le program i h k hh hk table
  have hp := querySize_pos program i h table
  omega

theorem code_registerBits : (code program i h k hh hk table).out * DirectWordWidth.width program table.data.size ≤
    28 * querySize program i h table ^ 2 := by
  have hw : DirectWordWidth.width program table.data.size ≤ querySize program i h table := by unfold querySize; omega
  calc
    _ ≤ (28 * querySize program i h table) * querySize program i h table :=
      Nat.mul_le_mul (code_registers_le program i h k hh hk table) hw
    _ = _ := by ring

theorem forward_native_bound : (compile (code program i h k hh hk table).code).nativeEvents ≤
    65536 * querySize program i h table ^ 3 := by
  let B := querySize program i h table
  let w := DirectWordWidth.width program table.data.size
  let c := code program i h k hh hk table
  have hcompile := compile_nativeEvents c.code
  have hB : 1 ≤ B := querySize_pos program i h table
  have hw : w ≤ B := by dsimp [w, B, querySize]; omega
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hsq : (w + 1) ^ 2 ≤ 4 * B ^ 2 := by
    have hp := Nat.pow_le_pow_left (show w + 1 ≤ 2 * B by omega) 2
    nlinarith
  have hbits : c.out * w ≤ 28 * B ^ 2 := code_registerBits program i h k hh hk table
  have hsteps : c.code.steps ≤ 26 * B := code_steps_le program i h k hh hk table
  have hfactor : 12 * (c.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w ≤ 2414 * B ^ 2 := by nlinarith
  calc
    _ ≤ (12 * (c.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) * c.code.steps := hcompile
    _ ≤ (2414 * B ^ 2) * (26 * B) := Nat.mul_le_mul hfactor hsteps
    _ = 62764 * B ^ 3 := by ring
    _ ≤ _ := by dsimp [B]; omega

theorem code_records : (code program i h k hh hk table).code.capturedRecords =
    table.data.size * (table.data.size.log2 + 3) + 2 := by
  simp only [code, DirectWordProgram.code, DirectWordProgram.lookupStage, Program.capturedRecords_append,
    SignedBitCoordinateWord.build_records, CompactWordPredicateResources.build_records,
    BinWordPredicateResources.lookup_records, CompactWordPredicateResources.digit_records,
    DirectWordProgram.splitCode, DirectWordProgram.distinctCode, CompactBoundaryWord.code,
    CompactBoundaryWord.guardCode, Program.single, Program.capturedRecords, Op.capturedRecords,
    RankRecoveryWordProgram.rankTable]
  ring

noncomputable def nativeEvents : ℕ := TableWordPhaseResources.nativeEvents
  (code program i h k hh hk table).code (selected program i h k hh hk table)

def tableReads : ℕ := TableWordPhaseResources.tableReads
  (code program i h k hh hk table).code (selected program i h k hh hk table)

def activeBits : ℕ := TableWordPhaseResources.activeBits
  (code program i h k hh hk table).code (selected program i h k hh hk table)

theorem nativeEvents_bound : nativeEvents program i h k hh hk table ≤ 524288 * querySize program i h table ^ 3 := by
  apply TableWordPhaseResources.nativeEvents_polynomial
  · exact querySize_pos program i h table
  · exact code_registers_le program i h k hh hk table
  · unfold querySize; omega
  · exact forward_native_bound program i h k hh hk table

theorem tableReads_bound : tableReads program i h k hh hk table ≤ 104 * querySize program i h table := by
  apply TableWordPhaseResources.tableReads_polynomial
  exact code_steps_le program i h k hh hk table

theorem activeBits_bound : activeBits program i h k hh hk table ≤ 32768 * querySize program i h table ^ 3 := by
  apply TableWordPhaseResources.activeBits_polynomial
  · exact querySize_pos program i h table
  · exact code_registers_le program i h k hh hk table
  · unfold querySize; omega
  · exact code_steps_le program i h k hh hk table

/-- No dimension or table-size efficiency assumption: the actual dictionary cap
and the encoded full-box population give a uniform input polynomial. -/
theorem querySize_from_population (hN : table.data.size ≤ Fintype.card (InputBox program)) :
    querySize program i h table ≤ 20 * ((programBounds program).length + programBits program + keyBits program + 20) := by
  have hp := hN.trans (program_population_le program)
  have hs := CountingResource.counter_size hp
  have hl := CoreResourceExecution.log2_le_of_le_power _ _ hp
  unfold querySize DirectWordWidth.width DirectWordWidth.parameter
  omega

end PESS.DirectHybridResources
