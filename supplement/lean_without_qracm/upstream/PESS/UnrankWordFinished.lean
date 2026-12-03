module

public import PESS.UnrankWordExecution

@[expose] public section

/-! Complete finite-word unranking, including its computed success flag. -/

namespace PESS.UnrankWordFinished

open PESS.TableWordProgram PESS.CountingAutomaton PESS.UnrankWordProgram
open PESS.UnrankWordExecution PESS.SignedWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

def acceptedState {q : ℕ} (accept : Fin q → Bool) : Option (Fin q) → Bool
  | none => false
  | some s => accept s

def terminalTable (w : ℕ) {q : ℕ} (accept : Fin q → Bool) : Table w :=
  captured w (fun s => PESS.WordArithmeticProgram.booleanWord w (acceptedState accept s))

def finishCode {w n q : ℕ} (accept : Fin q → Bool) (state rank : Fin n) : Program w n (n + 4) :=
  .step (.read (terminalTable w accept) state) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.equal (old rank 2) (fresh (n := n) (k := 2) 1 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n := n) (k := 3) 2 (by decide))
    (fresh (n := n) (k := 3) 0 (by decide)) (fresh (n := n) (k := 3) 1 (by decide)))) <|
  .done _

def flagResult {n : ℕ} : Fin (n + 4) := fresh 3 (by decide)

theorem finishCode_steps {w n q : ℕ} (accept : Fin q → Bool) (state rank : Fin n) :
    (finishCode (w := w) accept state rank).steps = 4 := rfl

theorem finishCode_capturedRecords {w n q : ℕ} (accept : Fin q → Bool) (state rank : Fin n) :
    (finishCode (w := w) accept state rank).capturedRecords = q + 1 := by
  simp [finishCode, Program.capturedRecords, Op.capturedRecords, terminalTable, captured]

theorem finishCode_value {w n q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w)
    (accept : Fin q → Bool) (state rank : Fin n) (values : Fin n → BitVec w)
    (s : Option (Fin q)) (z : ℕ) (hz : z < 2 ^ w)
    (hs : values state = stateWord w s) (hr : values rank = BitVec.ofNat w z) :
    ((finishCode accept state rank).eval values flagResult).getLsbD 0 =
      (acceptedState accept s && z == 0) := by
  have ht : (terminalTable w accept).read (values state) =
      PESS.WordArithmeticProgram.booleanWord w (acceptedState accept s) := by
    rw [hs]
    exact captured_read hq _ _
  have hzword : ((BitVec.ofNat w z) == (0 : BitVec w)) = (z == 0) := by
    by_cases h : z = 0
    · simp [h]
    · have hword : BitVec.ofNat w z ≠ 0#w := by
        intro he
        have hn := congrArg BitVec.toNat he
        apply h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz, BitVec.toNat_zero, Nat.zero_mod] using hn
      simpa [h] using hword
  simp only [finishCode, Program.eval, Op.eval, PESS.WordArithmeticProgram.Op.eval, flagResult,
    snoc_old (n := n) (k := 0), snoc_old (n := n) (k := 1), snoc_old (n := n) (k := 2),
    snoc_fresh (n := n) (k := 0), snoc_fresh (n := n) (k := 1),
    snoc_fresh (n := n) (k := 2), snoc_fresh (n := n) (k := 3),
    old_zero, Nat.reduceLT, ↓reduceDIte, booleanWord_lsb hw, ht, hr, hzword]
  cases acceptedState accept s <;> cases hz0 : z == 0 <;>
    simp [hz0, PESS.WordArithmeticProgram.booleanWord, hw]

theorem trace_rank_le {q : ℕ} (cells : List (Step q × Row q)) (s : Option (Fin q)) (z : ℕ) :
    (trace cells s z).rank ≤ z := by
  induction cells generalizing s z with
  | nil => rfl
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      exact (ih _ _).trans (residualRank_le t row s z)

structure Finished (w n : ℕ) where
  out : ℕ
  code : Program w n out
  flag : Fin out
  choices : List (Fin out)

def build {w n q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (state rank : Fin n) : Finished w n :=
  let d := PESS.UnrankWordExecution.build cells state rank
  let f := finishCode accept d.state d.rank
  ⟨d.out + 4, d.code.append f, flagResult,
    d.choices.map (Fin.castLE f.le)⟩

def decode {w n : ℕ} (d : Finished w n) (values : Fin n → BitVec w) : Option (List Bool) :=
  let result := d.code.eval values
  if (result d.flag).getLsbD 0 then some (bits result d.choices) else none

theorem bits_prefix {w n m : ℕ} (p : Program w n m) (values : Fin n → BitVec w)
    (choices : List (Fin n)) :
    bits (p.eval values) (choices.map (Fin.castLE p.le)) = bits values choices := by
  simp [bits, List.map_map, Program.eval_prefix]

theorem build_steps {w n q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (state rank : Fin n) : (build (w := w) accept cells state rank).code.steps = 7 * cells.length + 4 := by
  simp only [build, Program.steps_append, PESS.UnrankWordExecution.build_steps, finishCode_steps]

theorem build_choices_length {w n q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (state rank : Fin n) : (build (w := w) accept cells state rank).choices.length = cells.length := by
  simp only [build, List.length_map, PESS.UnrankWordExecution.build_choices_length]

theorem build_out {w n q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (state rank : Fin n) : (build (w := w) accept cells state rank).out = n + 7 * cells.length + 4 := by
  simp only [build, PESS.UnrankWordExecution.build_out]

theorem build_capturedRecords {w n q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (state rank : Fin n) :
    (build (w := w) accept cells state rank).code.capturedRecords = (3 * cells.length + 1) * (q + 1) := by
  simp only [build, Program.capturedRecords_append, PESS.UnrankWordExecution.build_capturedRecords,
    finishCode_capturedRecords]
  ring

theorem build_correct {w n q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w)
    (accept : Fin q → Bool) (cells : List (Step q × Row q))
    (hrows : ∀ cell ∈ cells, ∀ v : Fin q, cell.2[v] < 2 ^ w)
    (state rank : Fin n) (values : Fin n → BitVec w) (s : Option (Fin q)) (z : ℕ)
    (hz : z < 2 ^ w) (hs : values state = stateWord w s)
    (hr : values rank = BitVec.ofNat w z) :
    decode (build accept cells state rank) values = output accept (trace cells s z) := by
  have hd := PESS.UnrankWordExecution.build_correct hw hq cells hrows state rank values s z hz hs hr
  dsimp only at hd
  have hf := finishCode_value hw hq accept
    (PESS.UnrankWordExecution.build cells state rank).state
    (PESS.UnrankWordExecution.build cells state rank).rank
    ((PESS.UnrankWordExecution.build cells state rank).code.eval values)
    (trace cells s z).state (trace cells s z).rank
    ((trace_rank_le cells s z).trans_lt hz) hd.1 hd.2.1
  simp only [decode, build, Program.eval_append, hf, bits_prefix, hd.2.2, output]
  cases (trace cells s z).state with
  | none => simp [acceptedState]
  | some v => simp [acceptedState]

/-- Entire generated decoder, including its terminal flag, equals the
original eager-table unranking procedure on every represented rank. -/
theorem build_refines {w n q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w)
    (accept : Fin q → Bool) (steps : List (Step q)) (rows : List (Row q))
    (hlen : rows.length = steps.length)
    (hrows : ∀ row ∈ rows, ∀ v : Fin q, row[v] < 2 ^ w)
    (state rank : Fin n) (values : Fin n → BitVec w) (s : Fin q) (z : ℕ)
    (hz : z < 2 ^ w) (hs : values state = stateWord w (some s))
    (hr : values rank = BitVec.ofNat w z) :
    decode (build accept (steps.zip rows) state rank) values = unrankFrom accept steps rows s z := by
  rw [build_correct hw hq accept (steps.zip rows) ?_ state rank values (some s) z hz hs hr]
  · exact trace_refines accept steps rows hlen s z
  · intro cell hcell v
    exact hrows cell.2 (List.of_mem_zip hcell).2 v

theorem build_nativeEvents {w n q : ℕ} [NeZero w]
    (accept : Fin q → Bool) (cells : List (Step q × Row q)) (state rank : Fin n) :
    (PESS.TableWordProgram.compile (build (w := w) accept cells state rank).code).nativeEvents ≤
      (12 * ((n + 7 * cells.length + 4) * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) *
        (7 * cells.length + 4) := by
  simpa only [build_out, build_steps] using
    PESS.TableWordProgram.compile_nativeEvents (build (w := w) accept cells state rank).code

end PESS.UnrankWordFinished
