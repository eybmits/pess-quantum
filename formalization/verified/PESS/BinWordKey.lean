module

public import PESS.SignedKeyWordProgram

@[expose] public section

/-!
# The complete bin-rank signed-key program

One captured-table decoder is followed by a literal signed accumulation and
its computed success guard. The final selected word is exactly the original
rank key, including zero on every invalid padded rank.
-/

namespace PESS.BinWordKey

open PESS.TableWordProgram PESS.SignedWordProgram PESS.CountingBitAdditive
open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox

set_option maxRecDepth 2000
set_option maxHeartbeats 2500000

def guardCode {w n : ℕ} (flag key : Fin n) : PESS.TableWordProgram.Program w n (n + 2) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old flag 1) (old key 1) (fresh (n := n) (k := 1) 0 (by decide)))) <|
  .done _

def guardResult {n : ℕ} : Fin (n + 2) := fresh 1 (by decide)

theorem guard_value {w n : ℕ} (flag key : Fin n) (values : Fin n → BitVec w) :
    (guardCode flag key).eval values guardResult =
      if (values flag).getLsbD 0 then values key else 0 := by
  simp only [guardCode, PESS.TableWordProgram.Program.eval, PESS.TableWordProgram.Op.eval,
    PESS.WordArithmeticProgram.Op.eval, guardResult,
    snoc_old (n := n) (k := 0), snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    old_zero, Nat.reduceLT, ↓reduceDIte]

def attach {w n : ℕ} (d : PESS.UnrankWordFinished.Finished w n)
    (program : PESS.CountingBitAdditive.Program) : PESS.SignedKeyWordProgram.Code w n :=
  let s := PESS.SignedKeyWordProgram.build ((program.flatten.map Prod.snd).zip d.choices)
  let g := guardCode (Fin.castLE s.code.le d.flag) s.result
  ⟨s.out + 2, (d.code.append s.code).append g, guardResult⟩

theorem attach_value {w n : ℕ} (d : PESS.UnrankWordFinished.Finished w n)
    (program : PESS.CountingBitAdditive.Program) (values : Fin n → BitVec w) :
    (attach d program).code.eval values (attach d program).result =
      PESS.SignedWord.encode w
        (((PESS.UnrankWordFinished.decode d values).map (placeKey program.flatten)).getD 0) := by
  simp only [attach, PESS.TableWordProgram.Program.eval_append, guard_value,
    PESS.TableWordProgram.Program.eval_prefix, PESS.SignedKeyWordProgram.build_value,
    PESS.SignedKeyWordProgram.sumValue_placeKey, PESS.UnrankWordFinished.decode]
  split <;> simp [PESS.SignedWord.encode]

theorem flatten_length (program : PESS.CountingBitAdditive.Program) :
    program.flatten.length = PESS.CountingResource.programBits program := by
  simp [List.length_flatten, PESS.CountingResource.programBits]

theorem attach_steps {w n : ℕ} (d : PESS.UnrankWordFinished.Finished w n)
    (program : PESS.CountingBitAdditive.Program)
    (hlen : d.choices.length = PESS.CountingResource.programBits program) :
    (attach d program).code.steps = d.code.steps + 4 * PESS.CountingResource.programBits program + 3 := by
  simp only [attach, PESS.TableWordProgram.Program.steps_append, PESS.SignedKeyWordProgram.build_steps,
    List.length_zip, List.length_map, flatten_length, hlen, Nat.min_self,
    guardCode, PESS.TableWordProgram.Program.steps]
  omega

variable {p : ℕ} [NeZero p] (program : PESS.CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def codeAt (w : ℕ) : PESS.SignedKeyWordProgram.Code w 2 :=
  attach (PESS.BinWordDecoder.codeAt w C.table) program

theorem table_bits : bitLength C.table.digits = PESS.CountingResource.programBits program := by
  rw [C.table_eq]
  exact PESS.CountingRankerCost.reduced_bitLength program

theorem parsed_key (word : List Bool)
    (hlen : word.length = bitLength C.table.digits) :
    listKey program ((parseBits C.table.digits word).map PESS.CountingDigits.value) =
      placeKey program.flatten word := by
  have hd : C.table.digits = reduced p program := by rw [C.table_eq]; rfl
  rw [hd]
  exact PESS.SignedKeyWordProgram.parsed_key program word (hlen.trans (table_bits program C))

theorem key_option_eq (w z : ℕ) :
    ((PESS.BinWordDecoder.bitsAt w C.table z).map (placeKey program.flatten)).getD 0 =
      ((PESS.BinWordDecoder.numbersAt w C.table z).map (listKey program)).getD 0 := by
  unfold PESS.BinWordDecoder.numbersAt
  cases hb : PESS.BinWordDecoder.bitsAt w C.table z with
  | none => rfl
  | some word =>
      simp only [Option.map_some, Option.getD_some]
      exact (parsed_key program C word (PESS.BinWordDecoder.bitsAt_length C w z word hb)).symm

theorem decoded_key (z : C.ranked.Rank) :
    ((decodePrepared C.table z.val).map (listKey program)).getD 0 =
      C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z := by
  change _ = if h : z.val < C.table.size then
      PESS.FixedPredicateExecution.signedKey program (C.decodedBox ⟨z.val, h⟩) else 0
  by_cases hz : z.val < C.table.size
  · have hd := C.decodedList_eq ⟨z.val, hz⟩
    simp only [hd, hz, ↓reduceDIte, Option.map_some, Option.getD_some,
      PESS.FixedPredicateExecution.signedKey, C.decodedBox_toList]
  · have hd : decodePrepared C.table z.val = none := by
      rw [C.table_eq, prepared_decode_eq]
      apply (numeric_unrank_none_iff (reduced p program) r z.val).mpr
      rw [← prepared_size_eq]
      rw [← C.table_eq]
      omega
    simp only [hd, hz, ↓reduceDIte, Option.map_none, Option.getD_none]

/-- Every padded bin-rank input has the exact original signed rank-key bits
after executing this concrete decoder/accumulator/guard program. -/
theorem codeAt_output (w : ℕ) (hw : PESS.BinWordDecoder.width C.table ≤ w)
    (z : C.ranked.Rank) :
    (codeAt program C w).code.eval (PESS.BinWordDecoder.inputsAt w C.table z.val)
        (codeAt program C w).result =
      PESS.SignedWord.encode w (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) := by
  rw [codeAt, attach_value]
  change PESS.SignedWord.encode w
    (((PESS.BinWordDecoder.bitsAt w C.table z.val).map (placeKey program.flatten)).getD 0) = _
  rw [key_option_eq, PESS.BinWordDecoder.numbersAt_eq C w hw z, decoded_key]

def width : ℕ := PESS.BinWordDecoder.width C.table + (PESS.CountingBitAdditive.width program).log2 + 3

theorem width_pos : 0 < width program C := by unfold width; omega

instance width_neZero : NeZero (width program C) := ⟨(width_pos program C).ne'⟩

def code : PESS.SignedKeyWordProgram.Code (width program C) 2 := codeAt program C (width program C)

theorem code_output (z : C.ranked.Rank) :
    (code program C).code.eval (PESS.BinWordDecoder.inputsAt (width program C) C.table z.val)
        (code program C).result =
      PESS.SignedWord.encode (width program C)
        (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) :=
  codeAt_output program C _ (by unfold width; omega) z

theorem rankKey_fits (z : C.ranked.Rank) :
    PESS.SignedWord.Fits (width program C)
      (C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z) := by
  have hb : |C.ranked.rankKey (PESS.FixedPredicateExecution.signedKey program) z| ≤
      (PESS.CountingBitAdditive.width program : ℤ) := by
    unfold PESS.DenseAlgorithmRanked.Ranked.rankKey
    split_ifs
    · exact listKey_abs_le program _
    · simp
  have hp : (PESS.CountingBitAdditive.width program : ℤ) < (2 : ℤ) ^ (width program C - 1) := by
    have hn := (Nat.lt_log2_self (n := PESS.CountingBitAdditive.width program)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (show (PESS.CountingBitAdditive.width program).log2 + 1 ≤ width program C - 1 by unfold width; omega))
    exact_mod_cast hn
  have ha := abs_lt.mp (hb.trans_lt hp)
  exact ⟨ha.1.le, ha.2⟩

theorem code_steps : (code program C).code.steps = 11 * PESS.CountingResource.programBits program + 7 := by
  have hl : (PESS.BinWordDecoder.codeAt (width program C) C.table).choices.length =
      PESS.CountingResource.programBits program := by
    simp only [PESS.BinWordDecoder.codeAt, PESS.UnrankWordFinished.build_choices_length,
      PESS.BinWordDecoder.cells_length C, table_bits program C]
  unfold code codeAt
  rw [attach_steps _ _ hl]
  simp only [PESS.BinWordDecoder.codeAt,
    PESS.UnrankWordFinished.build_steps, PESS.BinWordDecoder.cells_length C, table_bits program C]
  omega

theorem codeAt_steps (w : ℕ) : (codeAt program C w).code.steps =
    11 * PESS.CountingResource.programBits program + 7 := by
  have hl : (PESS.BinWordDecoder.codeAt w C.table).choices.length =
      PESS.CountingResource.programBits program := by
    simp only [PESS.BinWordDecoder.codeAt, PESS.UnrankWordFinished.build_choices_length,
      PESS.BinWordDecoder.cells_length C, table_bits program C]
  unfold codeAt
  rw [attach_steps _ _ hl]
  simp only [PESS.BinWordDecoder.codeAt, PESS.UnrankWordFinished.build_steps,
    PESS.BinWordDecoder.cells_length C, table_bits program C]
  omega

end PESS.BinWordKey
