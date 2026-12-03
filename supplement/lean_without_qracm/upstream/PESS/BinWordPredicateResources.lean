module

public import PESS.BinWordPredicate

@[expose] public section

/-! Resource bounds on the literal complete bin-predicate instruction sequence. -/

namespace PESS.BinWordPredicateResources

open PESS.TableWordProgram

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

theorem arithmetic_records {w n m : ℕ} (p : PESS.WordArithmeticProgram.Program w n m) :
    (PESS.TableWordProgram.arithmetic p).capturedRecords = 0 := by
  induction p with
  | done _ => rfl
  | step op rest ih => simp only [arithmetic, Program.capturedRecords, Op.capturedRecords, ih, zero_add]

theorem lookup_step_records {w n N : ℕ} (keys : Vector ℤ N) (lo len found target : Fin n) :
    (PESS.FixedLookupWordProgram.stepCode (w := w) keys lo len found target).capturedRecords = N := by
  simp [PESS.FixedLookupWordProgram.stepCode, Program.capturedRecords_append,
    PESS.FixedLookupWordProgram.beforeCode, arithmetic_records,
    PESS.FixedLookupWordProgram.preCode, PESS.FixedLookupWordProgram.tailCode,
    Program.capturedRecords, Op.capturedRecords, PESS.FixedLookupWordProgram.keyTable]

theorem lookup_build_records {w n N : ℕ} (keys : Vector ℤ N) (k : ℕ) (lo len found target : Fin n) :
    (PESS.FixedLookupWordExecution.build (w := w) keys k lo len found target).code.capturedRecords = N * k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [PESS.FixedLookupWordExecution.build, Program.capturedRecords_append,
        lookup_step_records, ih]
      ring

theorem lookup_records {w n N : ℕ} (keys : Vector ℤ N) (target : Fin n) :
    (PESS.FixedLookupWordExecution.lookupCode w keys target).code.capturedRecords = N * (N.log2 + 1) := by
  simp [PESS.FixedLookupWordExecution.lookupCode, Program.capturedRecords_append,
    lookup_build_records, PESS.FixedLookupWordExecution.initialCode, Program.capturedRecords,
    Op.capturedRecords]

theorem attach_records {w n : ℕ} (d : PESS.UnrankWordFinished.Finished w n)
    (program : PESS.CountingBitAdditive.Program) :
    (PESS.BinWordKey.attach d program).code.capturedRecords = d.code.capturedRecords := by
  simp [PESS.BinWordKey.attach, Program.capturedRecords_append,
    PESS.SignedKeyWordProgram.build_capturedRecords, PESS.BinWordKey.guardCode,
    Program.capturedRecords, Op.capturedRecords]

variable {p : ℕ} [NeZero p] (program : PESS.CountingBitAdditive.Program) {r : ZMod p}
variable (C : PESS.CountingBox.Certified (PESS.CountingBitAdditive.reduced p program) r)
variable (table : PESS.SortedDictionary.Prepared C.ranked.Rank)
variable (captured : PESS.FixedPredicateExecution.CapturedDictionary program C table)

/-- This conservative literal counter even counts repeated references to
the same captured key vector as separate retained records. -/
theorem code_records : (PESS.BinWordPredicate.code program C table captured).code.capturedRecords =
    (3 * PESS.CountingResource.programBits program + 1) * (2 * p + 1) +
      table.data.size * (table.data.size.log2 + 2) + 1 := by
  simp only [PESS.BinWordPredicate.code, Program.capturedRecords_append, lookup_records,
    PESS.BinWordKey.codeAt, attach_records, PESS.BinWordDecoder.codeAt,
    PESS.UnrankWordFinished.build_capturedRecords, PESS.BinWordDecoder.cells_length C,
    PESS.BinWordKey.table_bits program C, PESS.RankRecoveryWordProgram.code,
    Program.capturedRecords, Op.capturedRecords, PESS.RankRecoveryWordProgram.rankTable]
  ring

def querySize : ℕ := PESS.BinWordPredicate.width program C table +
  PESS.CountingResource.programBits program + table.data.size.log2 + 20

theorem querySize_pos : 1 ≤ querySize program C table := by unfold querySize; omega

theorem code_steps_le : (PESS.BinWordPredicate.code program C table captured).code.steps ≤
    26 * querySize program C table := by
  rw [PESS.BinWordPredicate.code_steps]
  unfold querySize
  omega

theorem code_registers_le : (PESS.BinWordPredicate.code program C table captured).out ≤
    28 * querySize program C table := by
  have h := (PESS.BinWordPredicate.code program C table captured).code.registers_eq
  have hs := code_steps_le program C table captured
  have hp := querySize_pos program C table
  omega

/-- Actual SSA register storage, before adding the native arithmetic block's
temporary AIG work bits, is polynomial in the explicit descriptor size. -/
theorem code_registerBits :
    (PESS.BinWordPredicate.code program C table captured).out * PESS.BinWordPredicate.width program C table ≤
      28 * querySize program C table ^ 2 := by
  have hw : PESS.BinWordPredicate.width program C table ≤ querySize program C table := by
    unfold querySize
    omega
  calc
    _ ≤ (28 * querySize program C table) * querySize program C table :=
      Nat.mul_le_mul (code_registers_le program C table captured) hw
    _ = _ := by ring

/-- Literal emitted arithmetic-native event count. The coherent table-read
primitive is accounted for by the separate theorem below. -/
theorem nativeEvents_bound :
    (PESS.TableWordProgram.compile (PESS.BinWordPredicate.code program C table captured).code).nativeEvents ≤
      65536 * querySize program C table ^ 3 := by
  let B := querySize program C table
  let w := PESS.BinWordPredicate.width program C table
  let d := PESS.BinWordPredicate.code program C table captured
  have h := PESS.TableWordProgram.compile_nativeEvents d.code
  have hB : 1 ≤ B := querySize_pos program C table
  have hw : w ≤ B := by dsimp [w, B, querySize]; omega
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hsq : (w + 1) ^ 2 ≤ 4 * B ^ 2 := by
    have hp := Nat.pow_le_pow_left (show w + 1 ≤ 2 * B by omega) 2
    nlinarith
  have hbits : d.out * w ≤ 28 * B ^ 2 := code_registerBits program C table captured
  have hsteps : d.code.steps ≤ 26 * B := code_steps_le program C table captured
  have hfactor : 12 * (d.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w ≤ 2414 * B ^ 2 := by
    nlinarith
  calc
    _ ≤ (12 * (d.out * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) * d.code.steps := h
    _ ≤ (2414 * B ^ 2) * (26 * B) := Nat.mul_le_mul hfactor hsteps
    _ = 62764 * B ^ 3 := by ring
    _ ≤ 65536 * querySize program C table ^ 3 := by dsimp [B]; omega

theorem tableReads_bound :
    (PESS.TableWordProgram.compile (PESS.BinWordPredicate.code program C table captured).code).tableReads ≤
      26 * querySize program C table :=
  (PESS.TableWordProgram.compile_tableReads _).trans (code_steps_le program C table captured)

end PESS.BinWordPredicateResources
