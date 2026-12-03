module

public import PESS.UnrankWordProgram

@[expose] public section

/-!
# Complete fixed-path finite-word decoding

The emitted decoder program has exactly seven word instructions per input
bit. Its reads access only the captured transition and suffix-count vectors.
The resulting state, residual rank and output bits are jointly proved equal
to the ordinary natural-number unranking traversal, including invalid paths.
-/

namespace PESS.UnrankWordExecution

open PESS.TableWordProgram PESS.CountingAutomaton PESS.UnrankWordProgram

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

structure Outcome (q : ℕ) where
  bits : List Bool
  state : Option (Fin q)
  rank : ℕ

def trace {q : ℕ} : List (Step q × Row q) → Option (Fin q) → ℕ → Outcome q
  | [], s, z => ⟨[], s, z⟩
  | (t, row) :: rest, s, z =>
      let next := trace rest (selectedState t row s z) (residualRank t row s z)
      ⟨decide (¬ z < leftCount t row s) :: next.bits, next.state, next.rank⟩

def output {q : ℕ} (accept : Fin q → Bool) (result : Outcome q) : Option (List Bool) :=
  result.state.bind (fun s => if accept s && result.rank == 0 then some result.bits else none)

theorem trace_none {q : ℕ} (cells : List (Step q × Row q)) (z : ℕ) :
    (trace cells none z).state = none := by
  induction cells generalizing z with
  | nil => rfl
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      simpa [trace, selectedState, nextState, leftCount, rowValue, branchValue, residualRank] using ih z

theorem output_none {q : ℕ} (accept : Fin q → Bool) (cells : List (Step q × Row q)) (z : ℕ) :
    output accept (trace cells none z) = none := by simp [output, trace_none]

theorem output_cons {q : ℕ} (accept : Fin q → Bool) (t : Step q) (row : Row q)
    (cells : List (Step q × Row q)) (s : Option (Fin q)) (z : ℕ) :
    output accept (trace ((t, row) :: cells) s z) =
      (output accept (trace cells (selectedState t row s z) (residualRank t row s z))).map
        (decide (¬ z < leftCount t row s) :: ·) := by
  simp only [trace, output]
  cases (trace cells (selectedState t row s z) (residualRank t row s z)).state with
  | none => rfl
  | some v =>
      simp only [Option.bind_some]
      split <;> simp_all

/-- Exact equality to the earlier eager-table decoder; no successful-rank
assumption is needed, so failed inputs also agree. -/
theorem trace_refines {q : ℕ} (accept : Fin q → Bool) (steps : List (Step q))
    (rows : List (Row q)) (hlen : rows.length = steps.length) (s : Fin q) (z : ℕ) :
    output accept (trace (steps.zip rows) (some s) z) = unrankFrom accept steps rows s z := by
  induction steps generalizing rows s z with
  | nil => simp [trace, output, unrankFrom]
  | cons t steps ih =>
      cases rows with
      | nil => simp at hlen
      | cons row rows =>
          have hr : rows.length = steps.length := by simpa using hlen
          rw [List.zip_cons_cons, output_cons]
          by_cases h : z < leftCount t row (some s)
          · simp only [selectedState, residualRank, h, ↓reduceIte, not_true_eq_false,
              decide_false, nextState, Option.bind_some]
            change _ = if z < branchValue (fun v => row[v]) (t s false) then _ else _
            change z < branchValue (fun v => row[v]) (t s false) at h
            rw [if_pos h]
            cases hv : t s false with
            | none => simp [output_none]
            | some v => simp only [ih _ hr]
          · simp only [selectedState, residualRank, h, ↓reduceIte, not_false_eq_true,
              decide_true, nextState, Option.bind_some]
            change _ = if z < branchValue (fun v => row[v]) (t s false) then _ else _
            change ¬ z < branchValue (fun v => row[v]) (t s false) at h
            rw [if_neg h]
            cases hv : t s true with
            | none => simp [output_none]
            | some v => simp only [ih _ hr, leftCount, rowValue, nextState, Option.bind_some]

structure Decoder (w n : ℕ) where
  out : ℕ
  code : Program w n out
  state : Fin out
  rank : Fin out
  choices : List (Fin out)

def build {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) : Decoder w n :=
  match cells with
  | [] => ⟨n, .done n, state, rank, []⟩
  | (t, row) :: rest =>
      let tail := build rest (stateResult (n := n)) (rankResult (n := n))
      ⟨tail.out, (stepCode t row state rank).append tail.code,
        tail.state, tail.rank, Fin.castLE tail.code.le (choiceResult (n := n)) :: tail.choices⟩

theorem build_steps {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) :
    (build (w := w) cells state rank).code.steps = 7 * cells.length := by
  induction cells generalizing n with
  | nil => simp [build, Program.steps]
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      simp only [build, Program.steps_append, stepCode_steps, ih, List.length_cons]
      omega

theorem build_choices_length {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) :
    (build (w := w) cells state rank).choices.length = cells.length := by
  induction cells generalizing n with
  | nil => rfl
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      simp only [build, List.length_cons, ih]

theorem build_out {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) :
    (build (w := w) cells state rank).out = n + 7 * cells.length := by
  rw [← build_steps cells state rank]
  exact (build cells state rank).code.registers_eq

/-- Literal stored records in the emitted decoder: two transition tables
and one suffix-count table per encoded bit, including the rejecting row. -/
theorem build_capturedRecords {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) :
    (build (w := w) cells state rank).code.capturedRecords = 3 * cells.length * (q + 1) := by
  induction cells generalizing n with
  | nil => simp [build, Program.capturedRecords]
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      simp only [build, Program.capturedRecords_append, stepCode_capturedRecords, ih, List.length_cons]
      ring

def bits {w n : ℕ} (values : Fin n → BitVec w) (choices : List (Fin n)) : List Bool :=
  choices.map (fun i => !(values i).getLsbD 0)

/-- Joint state/rank/word correctness of the exact generated shared-register program. -/
theorem build_correct {w n q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w)
    (cells : List (Step q × Row q))
    (hrows : ∀ cell ∈ cells, ∀ v : Fin q, cell.2[v] < 2 ^ w)
    (state rank : Fin n) (values : Fin n → BitVec w) (s : Option (Fin q)) (z : ℕ)
    (hz : z < 2 ^ w) (hs : values state = stateWord w s)
    (hr : values rank = BitVec.ofNat w z) :
    let d := build cells state rank
    d.code.eval values d.state = stateWord w (trace cells s z).state ∧
    d.code.eval values d.rank = BitVec.ofNat w (trace cells s z).rank ∧
    bits (d.code.eval values) d.choices = (trace cells s z).bits := by
  induction cells generalizing n s z with
  | nil => simp [build, trace, Program.eval, bits, hs, hr]
  | cons a cells ih =>
      rcases a with ⟨t, row⟩
      have hd := stepCode_correct hw hq t row (hrows _ (List.mem_cons_self ..))
        state rank values s z hz hs hr
      have htail := ih (fun cell hcell => hrows cell (List.mem_cons_of_mem _ hcell))
        stateResult rankResult ((stepCode t row state rank).eval values)
        (selectedState t row s z) (residualRank t row s z)
        ((residualRank_le t row s z).trans_lt hz) hd.1 hd.2.1
      dsimp only at htail
      simp only [build, Program.eval_append, trace]
      refine ⟨htail.1, htail.2.1, ?_⟩
      simp only [bits, List.map_cons]
      rw [Program.eval_prefix, hd.2.2]
      change (!decide (z < leftCount t row s)) :: _ = _
      rw [show (!decide (z < leftCount t row s)) = decide (¬ z < leftCount t row s) by
        by_cases h : z < leftCount t row s <;> simp [h]]
      exact congrArg (decide (¬ z < leftCount t row s) :: ·) htail.2.2

/-- Gate counts are obtained from the actual backend compilation of this decoder. -/
theorem build_nativeEvents {w n q : ℕ} [NeZero w]
    (cells : List (Step q × Row q)) (state rank : Fin n) :
    (PESS.TableWordProgram.compile (build (w := w) cells state rank).code).nativeEvents ≤
      (12 * ((n + 7 * cells.length) * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) *
        (7 * cells.length) := by
  simpa only [build_out, build_steps] using
    PESS.TableWordProgram.compile_nativeEvents (build (w := w) cells state rank).code

theorem build_tableReads {w n q : ℕ} (cells : List (Step q × Row q)) (state rank : Fin n) :
    (PESS.TableWordProgram.compile (build (w := w) cells state rank).code).tableReads ≤
      7 * cells.length := by
  simpa only [build_steps] using
    PESS.TableWordProgram.compile_tableReads (build (w := w) cells state rank).code

end PESS.UnrankWordExecution
