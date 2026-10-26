module

public import PESS.BinWordKey
public import PESS.RankRecoveryWordProgram

@[expose] public section

/-!
# The actual complete captured-table bin predicate program

The emitted instruction sequence performs bin unranking, signed-key
accumulation, logarithmic fixed-key lookup, a retained-rank read, and the
membership/distinctness checks. Its Boolean result is proved equal to the
predicate used by the actual amplitude-amplification/Born law.
-/

namespace PESS.BinWordPredicate

open PESS.CountingBitAdditive PESS.CountingBox PESS.CountingEncoding
open PESS.DenseAlgorithmRanked PESS.SortedDictionary

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

variable {p : ℕ} [NeZero p] (program : PESS.CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r) (table : Prepared C.ranked.Rank)
variable (captured : PESS.FixedPredicateExecution.CapturedDictionary program C table)

def width : ℕ := PESS.BinWordKey.width program C + table.data.size.log2 + 3

theorem width_large : 1 < width program C table := by unfold width; omega

instance width_neZero : NeZero (width program C table) := ⟨(by have := width_large program C table; omega)⟩

theorem decoder_width : PESS.BinWordDecoder.width C.table ≤ width program C table := by
  unfold width PESS.BinWordKey.width
  omega

theorem table_size_fit : table.data.size + 1 < 2 ^ width program C table := by
  have hn : table.data.size < 2 ^ (table.data.size.log2 + 1) := Nat.lt_log2_self
  have hp : 0 < 2 ^ (table.data.size.log2 + 1) := by positivity
  have ht : table.data.size + 1 < 2 ^ (table.data.size.log2 + 2) := by
    rw [show table.data.size.log2 + 2 = (table.data.size.log2 + 1) + 1 by omega, pow_succ]
    omega
  exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem fits_mono {a b : ℕ} (hab : a ≤ b) {z : ℤ} (hz : PESS.SignedWord.Fits a z) :
    PESS.SignedWord.Fits b z := by
  have hp : (2 : ℤ) ^ (a - 1) ≤ (2 : ℤ) ^ (b - 1) := by gcongr; omega
  exact ⟨(neg_le_neg hp).trans hz.1, hz.2.trans_le hp⟩

theorem key_fits (z : C.ranked.Rank) :
    PESS.SignedWord.Fits (width program C table)
      (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) :=
  fits_mono (by unfold width; omega) (PESS.BinWordKey.rankKey_fits program C z)

theorem captured_keys_fit (i : Fin table.data.size) :
    PESS.SignedWord.Fits (width program C table) captured.keys[i] := by
  rw [captured.key_eq]
  exact key_fits program C table table.data[i]

def ranks : Vector ℕ table.data.size := Vector.ofFn (fun i => table.data[i].val)

theorem rank_fits (z : C.ranked.Rank) : z.val < 2 ^ width program C table :=
  (PESS.BinWordDecoder.rank_fits C z).trans_le
    (Nat.pow_le_pow_right (by decide) (decoder_width program C table))

theorem ranks_fit (i : Fin table.data.size) : (ranks program C table)[i] < 2 ^ width program C table := by
  simp only [ranks, Fin.getElem_fin, Vector.getElem_ofFn]
  exact rank_fits program C table table.data[i.val]

theorem size_fits : C.table.size < 2 ^ width program C table := by
  have hb := PESS.BinWordDecoder.prepared_size_bound C
  exact hb.trans_lt (Nat.pow_lt_pow_right (by decide) (by
    unfold width PESS.BinWordKey.width PESS.BinWordDecoder.width
    omega))

def code : PESS.SignedKeyWordProgram.Code (width program C table) 2 :=
  let k := PESS.BinWordKey.codeAt program C (width program C table)
  let l := PESS.FixedLookupWordExecution.lookupCode (width program C table) captured.keys k.result
  let rank := Fin.castLE l.code.le (Fin.castLE k.code.le PESS.BinWordDecoder.rankRegister)
  let finish := PESS.RankRecoveryWordProgram.code (ranks program C table) C.table.size rank l.result
  ⟨l.out + 10, (k.code.append l.code).append finish, PESS.RankRecoveryWordProgram.result⟩

def inputs (z : C.ranked.Rank) : Fin 2 → BitVec (width program C table) :=
  PESS.BinWordDecoder.inputsAt (width program C table) C.table z.val

def index (z : C.ranked.Rank) : Option (Fin table.data.size) :=
  (PESS.FixedLookup.lookup (fun i : Fin table.data.size => captured.keys[i])
    (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z)).index

theorem index_marker (z : C.ranked.Rank) :
    (decide (z.val < C.table.size) &&
      ((index program C table captured z).map (fun i => decide (z.val ≠ (ranks program C table)[i]))).getD false) =
    (PESS.DenseAlgorithmRankOracle.recover C.ranked (PESS.FixedPredicateExecution.signedKey program) table z).isSome := by
  have hk : (fun i : Fin table.data.size => captured.keys[i]) =
      tableKey (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program)) table :=
    funext captured.key_eq
  unfold index
  rw [hk]
  change _ = (if z.val < C.table.size then
      ((PESS.FixedLookup.lookup (tableKey (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program)) table)
        (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z)).index.map (fun i => table.data[i])).bind
          (fun t => if z = t then none else some (z, t)) else none).isSome
  by_cases hz : z.val < C.table.size
  · simp only [hz, decide_true, Bool.true_and, ↓reduceIte]
    cases hi : (PESS.FixedLookup.lookup
      (tableKey (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program)) table)
      (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z)).index with
    | none => rfl
    | some i =>
        simp only [Option.map_some, Option.getD_some, Option.bind_some, ranks,
          Fin.getElem_fin, Vector.getElem_ofFn]
        by_cases he : z = table.data[i.val]
        · simp [he]
        · have hne : z.val ≠ table.data[i.val].val := by intro h; exact he (Fin.ext h)
          simp [he, hne]
  · simp [hz]

/-- All stages of the concrete word program compute the exact dense-search
predicate on every padded rank, with every numerical range premise discharged. -/
theorem code_output (z : C.ranked.Rank) :
    (((code program C table captured).code.eval (inputs program C table z))
      (code program C table captured).result).getLsbD 0 =
    (PESS.DenseAlgorithmRankOracle.recover C.ranked (PESS.FixedPredicateExecution.signedKey program) table z).isSome := by
  let k := PESS.BinWordKey.codeAt program C (width program C table)
  let l := PESS.FixedLookupWordExecution.lookupCode (width program C table) captured.keys k.result
  let values := k.code.eval (inputs program C table z)
  have hk : values k.result = PESS.SignedWord.encode (width program C table)
      (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) :=
    PESS.BinWordKey.codeAt_output program C _ (decoder_width program C table) z
  have hl := PESS.FixedLookupWordExecution.lookupCode_correct
    (width_large program C table) (table_size_fit program C table) captured.keys
    (captured_keys_fit program C table captured) k.result values
    (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) (key_fits program C table z) hk
  have hr : l.code.eval values (Fin.castLE l.code.le (Fin.castLE k.code.le PESS.BinWordDecoder.rankRegister)) =
      BitVec.ofNat (width program C table) z.val := by
    rw [PESS.TableWordProgram.Program.eval_prefix]
    exact k.code.eval_prefix (inputs program C table z) PESS.BinWordDecoder.rankRegister
  have hf := PESS.RankRecoveryWordProgram.code_correct (by have := width_large program C table; omega)
    (ranks program C table) (table_size_fit program C table) (ranks_fit program C table)
    C.table.size z.val (size_fits program C table) (rank_fits program C table z)
    (index program C table captured z)
    (Fin.castLE l.code.le (Fin.castLE k.code.le PESS.BinWordDecoder.rankRegister)) l.result
    (l.code.eval values) hr hl
  rw [index_marker program C table captured z] at hf
  simpa only [code, PESS.TableWordProgram.Program.eval_append, k, l, values] using hf

def predicate (z : C.ranked.Rank) : Bool :=
  (((code program C table captured).code.eval (inputs program C table z))
    (code program C table captured).result).getLsbD 0

theorem predicate_eq (z : C.ranked.Rank) : predicate program C table captured z =
    PESS.FixedPredicateExecution.predicate program C table captured z := by
  rw [predicate, code_output, PESS.FixedPredicateExecution.predicate,
    PESS.FixedPredicateExecution.recover_output]

/-- Exact substitution of the full concrete predicate program into the
executed finite-iteration quantum search law. -/
theorem searchLaw_eq (iterations : ℕ) :
    PESS.SearchTrace.searchLawAt (predicate program C table captured) iterations =
      PESS.SearchTrace.searchLawAt
        (fun z => (PESS.DenseAlgorithmBin.recoverPrepared
          (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program)) C.ranked.validRanks table z).isSome)
        iterations := by
  rw [funext (predicate_eq program C table captured)]
  exact PESS.FixedPredicateExecution.searchLaw_eq program C table captured iterations

theorem code_steps : (code program C table captured).code.steps =
    11 * PESS.CountingResource.programBits program + 26 * (table.data.size.log2 + 1) + 20 := by
  simp only [code, PESS.TableWordProgram.Program.steps_append, PESS.BinWordKey.codeAt_steps,
    PESS.FixedLookupWordExecution.lookupCode_steps, PESS.RankRecoveryWordProgram.code,
    PESS.TableWordProgram.Program.steps]
  omega

end PESS.BinWordPredicate
