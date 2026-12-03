module
public import PESS.CountingEncoding

@[expose] public section

/-!
# Executed table-construction and decoding work

The instrumented procedures below return both the actual result and a work
counter. A state transition, terminal test, natural comparison/addition/
subtraction, array read/write, or list constructor is one operation. Their
bit cost is separate: transitions and counters have the explicitly proved
finite widths. The counters do not charge an exponential language enumeration.

The `*_output` theorems identify these instrumented implementations with the
compiled table and fixed-table decoder already used by the dense solver.
-/

namespace PESS.CountingCost

open scoped BigOperators
open PESS.CountingAutomaton PESS.CountingDigits PESS.CountingEncoding

variable {q : ℕ}

/-- A failed transition performs no table read; a live transition reads one counter. -/
def readWithCost (row : Row q) : Option (Fin q) → ℕ × ℕ
  | none => (0, 0)
  | some s => (row[s], 1)

theorem read_output (row : Row q) (s : Option (Fin q)) :
    (readWithCost row s).1 = branchValue (fun v => row[v]) s := by
  cases s <;> rfl

theorem read_work (row : Row q) (s : Option (Fin q)) :
    (readWithCost row s).2 ≤ 1 := by cases s <;> simp [readWithCost]

/-- Two state transitions, up to two counter reads, and one addition. -/
def entryWithCost (t : Step q) (row : Row q) (s : Fin q) : ℕ × ℕ :=
  let a := readWithCost row (t s false)
  let b := readWithCost row (t s true)
  (a.1 + b.1, a.2 + b.2 + 3)

theorem entry_output (t : Step q) (row : Row q) (s : Fin q) :
    (entryWithCost t row s).1 = (nextRow t row)[s] := by
  simp [entryWithCost, nextRow, read_output]

theorem entry_work (t : Step q) (row : Row q) (s : Fin q) :
    (entryWithCost t row s).2 ≤ 5 := by
  have ha := read_work row (t s false)
  have hb := read_work row (t s true)
  simp only [entryWithCost]
  omega

/-- The entry vector is computed once; the second pass writes the numerical row. -/
def rowWithCost (t : Step q) (row : Row q) : Row q × ℕ :=
  let entries := Vector.ofFn (entryWithCost t row)
  (entries.map Prod.fst, (∑ s : Fin q, entries[s].2) + 2 * q)

theorem row_output (t : Step q) (row : Row q) :
    (rowWithCost t row).1 = nextRow t row := by
  apply Vector.ext
  intro i hi
  simpa [rowWithCost] using entry_output t row ⟨i, hi⟩

theorem row_work (t : Step q) (row : Row q) :
    (rowWithCost t row).2 ≤ 7 * q := by
  have hs : (∑ s : Fin q, (entryWithCost t row s).2) ≤ ∑ _s : Fin q, 5 :=
    Finset.sum_le_sum (fun s _ => entry_work t row s)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  simpa [rowWithCost] using
    (show (∑ s : Fin q, (entryWithCost t row s).2) + 2 * q ≤ 7 * q by omega)

/-- Eager suffix rows with executed preprocessing work and one retained row pointer per bit. -/
def compileWithCost (accept : Fin q → Bool) : List (Step q) → (Row q × List (Row q)) × ℕ
  | [] => ((Vector.ofFn (fun s => if accept s then 1 else 0), []), 2 * q)
  | t :: ts =>
      let c := compileWithCost accept ts
      let r := rowWithCost t c.1.1
      ((r.1, c.1.1 :: c.1.2), c.2 + r.2 + 1)

theorem compile_output (accept : Fin q → Bool) (ts : List (Step q)) :
    (compileWithCost accept ts).1 = compile accept ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [compileWithCost, compile, row_output, ih]

/-- The entire table is constructed using a linear number of operations per state and bit. -/
theorem compile_work (accept : Fin q → Bool) (ts : List (Step q)) :
    (compileWithCost accept ts).2 ≤ 7 * ts.length * q + 2 * q + ts.length := by
  induction ts with
  | nil => simp [compileWithCost]
  | cons t ts ih =>
      have hr := row_work t (compileWithCost accept ts).1.1
      simp only [compileWithCost, List.length_cons]
      nlinarith

/-- The decoder follows a single path in the fixed row table and counts its actual branches. -/
def unrankWithCost (accept : Fin q → Bool) :
    List (Step q) → List (Row q) → Fin q → ℕ → Option (List Bool) × ℕ
  | [], _, s, z => (if accept s && z == 0 then some [] else none, 3)
  | _ :: _, [], _, _ => (none, 1)
  | t :: ts, next :: rows, s, z =>
      let left := readWithCost next (t s false)
      if z < left.1 then
        match t s false with
        | none => (none, left.2 + 4)
        | some v =>
            let r := unrankWithCost accept ts rows v z
            (r.1.map (false :: ·), r.2 + left.2 + 5)
      else
        match t s true with
        | none => (none, left.2 + 4)
        | some v =>
            let r := unrankWithCost accept ts rows v (z - left.1)
            (r.1.map (true :: ·), r.2 + left.2 + 6)

theorem unrank_output (accept : Fin q → Bool) (ts : List (Step q)) (rows : List (Row q))
    (s : Fin q) (z : ℕ) :
    (unrankWithCost accept ts rows s z).1 = unrankFrom accept ts rows s z := by
  induction ts generalizing rows s z with
  | nil => rfl
  | cons t ts ih =>
      cases rows with
      | nil => rfl
      | cons next rows =>
          simp only [unrankWithCost, unrankFrom, read_output]
          split_ifs
          · cases t s false <;> simp [ih]
          · cases t s true <;> simp [ih]

/-- No table reconstruction occurs in a query: at most seven operations per encoded bit. -/
theorem unrank_work (accept : Fin q → Bool) (ts : List (Step q)) (rows : List (Row q))
    (s : Fin q) (z : ℕ) :
    (unrankWithCost accept ts rows s z).2 ≤ 7 * ts.length + 3 := by
  induction ts generalizing rows s z with
  | nil => simp [unrankWithCost]
  | cons t ts ih =>
      cases rows with
      | nil => simp [unrankWithCost]
      | cons next rows =>
          have hl := read_work next (t s false)
          simp only [unrankWithCost, List.length_cons]
          split_ifs
          · cases he : t s false with
            | none => simp only [readWithCost]; omega
            | some v =>
                have hr := ih rows v z
                simp only [readWithCost]
                omega
          · cases he : t s true with
            | none => dsimp only; omega
            | some v =>
                have hr := ih rows v (z - (readWithCost next (t s false)).1)
                dsimp only
                omega

variable {p : ℕ} [NeZero p]

/-- The costed constructor stores the same numerical-bin table as `prepareBin`. -/
def prepareWithCost (digits : List (List (Place p))) (r : ZMod p) : PreparedBin p × ℕ :=
  let c := compileWithCost terminal (boxSteps digits)
  let s := stateEquiv p (false, r)
  ({ digits := digits, rows := c.1.2, start := s, size := c.1.1[s] }, c.2 + 1)

theorem prepare_output (digits : List (List (Place p))) (r : ZMod p) :
    (prepareWithCost digits r).1 = prepareBin digits r := by
  simp [prepareWithCost, prepareBin, compile_output]

theorem prepare_work (digits : List (List (Place p))) (r : ZMod p) :
    (prepareWithCost digits r).2 ≤ 14 * bitLength digits * p + 4 * p + bitLength digits + 1 := by
  have h := compile_work (terminal (p := p)) (boxSteps digits)
  rw [boxSteps_length] at h
  simp only [prepareWithCost]
  nlinarith

/-- The traversal portion of every query has a linear encoded-length bound. -/
theorem prepared_query_work (bin : PreparedBin p) (z : ℕ) :
    (unrankWithCost terminal (boxSteps bin.digits) bin.rows bin.start z).2 ≤
      7 * bitLength bin.digits + 3 := by
  simpa [boxSteps_length] using unrank_work terminal (boxSteps bin.digits) bin.rows bin.start z

end PESS.CountingCost
