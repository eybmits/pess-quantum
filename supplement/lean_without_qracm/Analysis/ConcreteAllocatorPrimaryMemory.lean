import Analysis.ConcreteAllocatorRAMSort
import Historical.IntegerRunResourcesEnumerate

/-!
Ordinary word traffic for the dense and measured primary rank table.
Each row has one counter per automaton state. The original two-pass
constructor has a temporary (counter, local-charge) vector as well as a
retained counter vector. Old rows are shared by head reference. Neither
the constructor nor the ordinal selector copies a previously built row.
-/
namespace PESS.ConcreteAllocatorPrimaryMemory

open ConcreteAllocatorRAM CountingAutomaton CountingCost

variable {q : ℕ}

/-- The two passes share the temporary entry vector. Count two ordinary
words for each value/charge pair, one for each retained counter, and
two reads for the value and charge fields. The transition counter also
bounds the ordinary reads of the successor row. -/
def row (step : Step q) (next : CountingAutomaton.Row q) : Measured (CountingAutomaton.Row q) :=
  let entries := Vector.ofFn (entryWithCost step next)
  let entryWork := ∑ s : Fin q, entries[s].2
  ⟨entries.map Prod.fst,entryWork+2*q,⟨entryWork+2*q,3*q⟩⟩

theorem row_value (step : Step q) (next : CountingAutomaton.Row q) :
    ((row step next).value,(row step next).count) = rowWithCost step next := rfl

theorem row_writes (step : Step q) (next : CountingAutomaton.Row q) :
    (row step next).traffic.writes = 3*q := rfl

theorem row_traffic (step : Step q) (next : CountingAutomaton.Row q) :
    (row step next).traffic.work ≤ 3*(rowWithCost step next).2 := by
  simp only [row,rowWithCost,Traffic.work]
  omega

/-- Two link words retain the formerly active row in the suffix list.
Each invocation's extra traffic also allows a constant-size resume frame
while recursively constructing the predecessor rows. -/
def compile (accept : Fin q → Bool) : List (Step q) → Measured (CountingAutomaton.Row q × List (CountingAutomaton.Row q))
  | [] => ⟨(Vector.ofFn (fun j => if accept j then 1 else 0),[]),2*q,⟨6,q+6⟩⟩
  | step::steps =>
    let suffix := compile accept steps
    let current := row step suffix.value.1
    ⟨(current.value,suffix.value.1::suffix.value.2),suffix.count+current.count+1,
      (suffix.traffic.append current.traffic).append ⟨6,8⟩⟩

theorem compile_value (accept : Fin q → Bool) (steps : List (Step q)) :
    ((compile accept steps).value,(compile accept steps).count) = compileWithCost accept steps := by
  induction steps with
  | nil => rfl
  | cons step steps old =>
    have tailValue := congrArg Prod.fst old
    have tailWork := congrArg Prod.snd old
    have rowValue := congrArg Prod.fst (row_value step (compile accept steps).value.1)
    have rowWork := congrArg Prod.snd (row_value step (compile accept steps).value.1)
    dsimp only at tailValue tailWork rowValue rowWork
    simp only [compile,compileWithCost]
    rw [rowValue,rowWork,tailValue,tailWork]

theorem compile_writes (accept : Fin q → Bool) (steps : List (Step q)) :
    (compile accept steps).traffic.writes = q+6+steps.length*(3*q+8) := by
  induction steps with
  | nil => simp [compile]
  | cons step steps ih =>
    simp only [compile,Traffic.append,row_writes,ih,List.length_cons,Nat.succ_mul]
    omega

/-- This pays for all allocations even if the previous temporaries and every
list node remain live until the primary build returns. The additional
constant covers the initial and final control frame even for an empty table. -/
theorem compile_traffic (accept : Fin q → Bool) (steps : List (Step q)) :
    (compile accept steps).traffic.work ≤ 14*(compileWithCost accept steps).2+12 := by
  induction steps with
  | nil => simp only [compile,compileWithCost,Traffic.work]; omega
  | cons step steps ih =>
    have tail := congrArg Prod.fst (compile_value accept steps)
    have frame := row_traffic step (compile accept steps).value.1
    dsimp only at tail
    rw [tail] at frame
    simp only [compile,compileWithCost,Traffic.work,Traffic.append] at *
    rw [tail]
    omega

/-- Retained rows and their pointers fit within writes already charged by
this very build. Even counting two words per retained list node is safe. -/
theorem compiled_layout (accept : Fin q → Bool) (steps : List (Step q)) :
    let run := compile accept steps
    run.value.1.size + (run.value.2.map fun a => a.size).sum + 2*run.value.2.length ≤
      run.traffic.writes := by
  have erased := congrArg Prod.fst (compile_value accept steps)
  dsimp only at erased ⊢
  rw [erased,compile_output,compile_writes]
  have entries := CountingAutomaton.compiled_entries accept steps
  have links := CountingAutomaton.compile_rows accept steps
  rw [Vector.size,entries,links]
  nlinarith only [Nat.zero_le (steps.length*q)]

open PivotAccess CorrectionAccess CorrectionRank CountingEncoding CountingDigits

/-- Hoist the tracked primary DP out of the selected-label closure, exactly
like the ordinary build. This returns the actual ordinal-bin decoder and
one journal for the construction, independently of the number of labels. -/
def pivotBins (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)] :=
  let ds := digits [] ws p
  let compiled := compile terminal (boxSteps ds)
  ((fun (j : Fin p) => select ds compiled.value ((target [] 0 (j.val:ℤ) : ℤ) : ZMod (modulus [] p))),
    compiled.traffic)

theorem pivotBins_eq (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)] :
    (pivotBins ws p).1 = PivotAccess.pivotBins ws p := by
  have same := congrArg Prod.fst (compile_value terminal (boxSteps (digits [] ws p)))
  dsimp only at same
  simp only [pivotBins,PivotAccess.pivotBins,rows,same]

theorem pivotBins_paid (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)] :
    (pivotBins ws p).2.work ≤ 14*(rows (digits [] ws p)).2+12 :=
  compile_traffic _ _

end PESS.ConcreteAllocatorPrimaryMemory
