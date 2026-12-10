import Analysis.ConcreteAllocatorCounters

/-! Read compiled rank counts by their ordinary addresses during a query.
The decoder issues at most one arena read per encoded input bit. -/
namespace PESS.ConcreteAllocatorUnrank
open ConcreteAllocator ConcreteAllocatorCounters IntegerWordArena CountingAutomaton
open CountingDigits CountingEncoding CorrectionRank

noncomputable section

variable {q : ℕ}

def unrankAt (accept : Fin q → Bool) (lookup : ℕ → Fin q → ℕ) :
    List (Step q) → ℕ → Fin q → ℕ → Option (List Bool) × ℕ
  | [], _, s, z => (if accept s && z == 0 then some [] else none, 0)
  | t::ts, offset, s, z =>
    let next := t s false
    let left := branchValue (lookup offset) next
    let read := if next.isSome then 1 else 0
    if z < left then
      match next with
      | none => (none,read)
      | some v =>
        let answer := unrankAt accept lookup ts (offset+1) v z
        (answer.1.map (false :: ·),read+answer.2)
    else
      match t s true with
      | none => (none,read)
      | some v =>
        let answer := unrankAt accept lookup ts (offset+1) v (z-left)
        (answer.1.map (true :: ·),read+answer.2)

theorem unrankAt_reads (accept : Fin q → Bool) (lookup : ℕ → Fin q → ℕ)
    (ts : List (Step q)) (offset : ℕ) (s : Fin q) (z : ℕ) :
    (unrankAt accept lookup ts offset s z).2 ≤ ts.length := by
  induction ts generalizing offset s z with
  | nil => simp [unrankAt]
  | cons t ts ih =>
    have read : (if (t s false).isSome then 1 else 0) ≤ 1 := by split <;> omega
    simp only [unrankAt, List.length_cons]
    split
    · split
      · omega
      · next v _ => have h := ih (offset+1) v z; omega
    · split
      · omega
      · next v _ =>
        have h := ih (offset+1) v (z-branchValue (lookup offset) (t s false))
        omega

/-- Correctness of ordinary rank queries that read the given logical rows. -/
theorem unrankAt_eq (accept : Fin q → Bool) (lookup : ℕ → Fin q → ℕ)
    (ts : List (Step q)) (rows : List (Row q)) (offset : ℕ) (s : Fin q) (z : ℕ)
    (len : ts.length ≤ rows.length)
    (agree : ∀ (i : Fin rows.length) (j : Fin q), lookup (offset+i.val) j = (rows.get i)[j]) :
    (unrankAt accept lookup ts offset s z).1 = unrankFrom accept ts rows s z := by
  induction ts generalizing rows offset s z with
  | nil => rfl
  | cons t ts ih =>
    cases rows with
    | nil => simp at len
    | cons next rows =>
      have head : lookup offset = (fun j : Fin q => next[j]) := by
        funext j
        simpa using agree ⟨0, by simp⟩ j
      have tail (i : Fin rows.length) (j : Fin q) : lookup (offset+1+i.val) j = (rows.get i)[j] := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using agree i.succ j
      have shorter : ts.length ≤ rows.length := by simpa using len
      simp only [unrankAt, unrankFrom]
      rw [head]
      by_cases good : z < branchValue (fun v => next[v]) (t s false)
      · rw [ite_eq_left good, ite_eq_left good]
        cases t s false with
        | none => simp
        | some v => simp [ih rows (offset+1) v z shorter tail]
      · rw [ite_eq_right good, ite_eq_right good]
        cases t s true with
        | none => simp
        | some v => simp [ih rows (offset+1) v _ shorter tail]

variable {p : ℕ} [NeZero p]

def lookupSaved {n : ℕ} (state : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : state.live+cells ds ≤ capacity n)
    : ℕ → Fin (2*p) → ℕ :=
  let arena := save state ds width room
  let rows := (table ds).length
  fun i j =>
    if h : i < rows then
      let index := cell ds ⟨i,h⟩ j
      (arena.read ⟨state.live+index.val, Nat.add_lt_add_left index.isLt _⟩).val
    else 0

def querySaved {n : ℕ} (state : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : state.live+cells ds ≤ capacity n)
    (s : Fin (2*p)) (rank : ℕ) :=
  let lookup := lookupSaved state ds width room
  unrankAt terminal lookup (boxSteps ds) 1 s rank

/-- The actual ranked decoder using ordinary arena loads returns the same
path as the original pure compiled table, with a linear read count. -/
theorem query_saved {n : ℕ} (state : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : state.live+cells ds ≤ capacity n)
    (s : Fin (2*p)) (rank : ℕ) :
    let result := querySaved state ds width room s rank
    result.1 = (CountingCost.unrankWithCost terminal (boxSteps ds) (rows ds).1.2 s rank).1 ∧
      result.2 ≤ bitLength ds := by
  dsimp only [querySaved]
  constructor
  · rw [CountingCost.unrank_output]
    apply unrankAt_eq
    · simp [rows,CountingCost.compile_output,compile_rows]
    · intro i j
      have hi : i.succ.val < (table ds).length := i.succ.isLt
      have h : 1+i.val < (table ds).length := by simpa [Nat.add_comm] using hi
      have index : (⟨1+i.val,h⟩ : Fin (table ds).length) = i.succ := Fin.ext (by simp [Nat.add_comm])
      simp only [lookupSaved, dite_eq_left h]
      have same := congrArg (fun k : Fin (table ds).length =>
        ((save state ds width room).read (state.newCell room (payload ds width) (cell ds k j))).val) index
      exact same.trans (read_saved state ds width room i.succ j)
  · exact (unrankAt_reads terminal (lookupSaved state ds width room) (boxSteps ds) 1 s rank).trans_eq (boxSteps_length ds)

end
end PESS.ConcreteAllocatorUnrank
