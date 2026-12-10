import Analysis.ConcreteAllocator

/-! Place the ordinary decoder's actual compiled counter rows in the arena.
The row-by-residue address is the same in both dictionary kernels. -/
namespace PESS.ConcreteAllocatorCounters
open ConcreteAllocator IntegerWordArena IntegerPhaseMemory IntegerRunResources
open CountingAutomaton CountingEncoding CountingDigits CorrectionRank

noncomputable section

variable {p : ℕ} [NeZero p]

def table (ds : List (List (Place p))) : List (Row (2*p)) :=
  (rows ds).1.1 :: (rows ds).1.2

def cells (ds : List (List (Place p))) : ℕ := (table ds).length*(2*p)

theorem cells_eq (ds : List (List (Place p))) : cells ds = (bitLength ds+1)*(2*p) := by
  have count := compile_rows (CountingDigits.terminal (p:=p)) (CountingDigits.boxSteps ds)
  rw [boxSteps_length] at count
  simp only [cells, table, List.length_cons, rows, CountingCost.compile_output, count]

theorem cells_le_layout (ds : List (List (Place p))) : cells ds ≤ dpWords ds := by
  rw [cells_eq, (dp_layout ds).1]
  exact Nat.le_add_right _ _

omit [NeZero p] in
/-- Counter widths are valid for the actual digit lists of both ordinary
kernels. The arena also reserves a separate address field in each word. -/
theorem decoder_width (n : ℕ) (ws os : List ℕ) (len : ws.length+os.length ≤ maxLen n) :
    bitLength (CorrectionAccess.digits ws os p)+1 ≤ wordBits n := by
  rw [(digit_lengths ws os p).1]
  have arithmetic : 2*ws.length+os.length+1 ≤ 8*(n+1) := by unfold maxLen at len; omega
  exact arithmetic.trans (Nat.le_add_left _ _)

/-- Encode a selected counter row by row and state by state. -/
def payload {n : ℕ} (ds : List (List (Place p))) (width : bitLength ds+1 ≤ wordBits n) :
    Fin (cells ds) → Word n :=
  let actual := table ds
  fun i =>
    let indexed : Fin actual.length × Fin (2*p) := finProdFinEquiv.symm i
    let row := actual.get indexed.1
    let row_mem : row ∈ table ds := List.get_mem _ _
    encode (n:=n) row[indexed.2] (((dp_layout ds).2 row row_mem indexed.2).trans width)

def cell (ds : List (List (Place p))) (i : Fin (table ds).length) (j : Fin (2*p)) : Fin (cells ds) :=
  finProdFinEquiv (i,j)

theorem cell_injective (ds : List (List (Place p))) :
    Function.Injective (fun ij : Fin (table ds).length × Fin (2*p) => cell ds ij.1 ij.2) :=
  finProdFinEquiv.injective

def save {n : ℕ} (s : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : s.live+cells ds ≤ capacity n) : ConcreteAllocator.State n :=
  s.push room (payload ds width)

/-- Reads from the initialized physical counter interval give exactly the
entries of the already verified counting automaton. -/
theorem read_saved {n : ℕ} (s : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : s.live+cells ds ≤ capacity n)
    (i : Fin (table ds).length) (j : Fin (2*p)) :
    ((save s ds width room).read (s.newCell room (payload ds width) (cell ds i j))).val =
      ((table ds).get i)[j] := by
  unfold save
  rw [State.read_new]
  simp only [payload, cell, encode_exact, Equiv.symm_apply_apply]

/-- Pop releases the specific stored counter block and restores the data
that was live before it was filled. -/
theorem restore_saved {n : ℕ} (s : ConcreteAllocator.State n) (ds : List (List (Place p)))
    (width : bitLength ds+1 ≤ wordBits n) (room : s.live+cells ds ≤ capacity n) (old : Fin s.live) :
    ((save s ds width room).restore s.live (Nat.le_add_right ..)).read old = s.read old :=
  State.restored_reads s room (payload ds width) old


variable {p' : ℕ} [NeZero p']

/-- Put the two computed counter tables at the front of a larger phase
frame. Scratch that belongs to later routines is initialized separately. -/
def pairPayload {n k : ℕ} (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (_fit : cells a+cells b ≤ k) : Fin k → Word n :=
  let leftSize := cells a
  let rightSize := cells b
  let leftData := payload a aw
  let rightData := payload b bw
  fun i =>
    if h : i.val < leftSize+rightSize then
      let ab : Fin leftSize ⊕ Fin rightSize := finSumFinEquiv.symm ⟨i.val,h⟩
      match ab with
      | .inl left => leftData left
      | .inr right => rightData right
    else 0

/-- Reserve the materialized counter tables alongside the scratch for the
remainder of this same dictionary phase. -/
def pairRequest {n k : ℕ} (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (fit : cells a+cells b ≤ k) : State.Request n := ⟨k,pairPayload a b aw bw fit⟩

theorem pair_left {n k : ℕ} (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (fit : cells a+cells b ≤ k) (i : Fin (cells a)) :
    pairPayload a b aw bw fit (Fin.castLE fit (finSumFinEquiv (Sum.inl i))) = payload a aw i := by
  have h := (finSumFinEquiv (Sum.inl i : Fin (cells a) ⊕ Fin (cells b))).isLt
  simp only [pairPayload, Fin.val_castLE, h, dite_true, Fin.eta, Equiv.symm_apply_apply]

theorem pair_right {n k : ℕ} (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (fit : cells a+cells b ≤ k) (i : Fin (cells b)) :
    pairPayload a b aw bw fit (Fin.castLE fit (finSumFinEquiv (Sum.inr i))) = payload b bw i := by
  have h := (finSumFinEquiv (Sum.inr i : Fin (cells a) ⊕ Fin (cells b))).isLt
  simp only [pairPayload, Fin.val_castLE, h, dite_true, Fin.eta, Equiv.symm_apply_apply]


/-- Read a counter from the first materialized interval of a paired frame. -/
theorem read_pair_left {n k : ℕ} (state : ConcreteAllocator.State n)
    (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (fit : cells a+cells b ≤ k) (room : state.live+k ≤ capacity n)
    (i : Fin (table a).length) (j : Fin (2*p)) :
    let data := pairPayload a b aw bw fit
    let index := Fin.castLE fit (finSumFinEquiv (Sum.inl (cell a i j)))
    ((state.push room data).read (state.newCell room data index)).val = ((table a).get i)[j] := by
  dsimp only
  rw [State.read_new, pair_left]
  simp only [payload, cell, encode_exact, Equiv.symm_apply_apply]

/-- Read a counter from the second materialized interval of a paired frame. -/
theorem read_pair_right {n k : ℕ} (state : ConcreteAllocator.State n)
    (a : List (List (Place p))) (b : List (List (Place p')))
    (aw : bitLength a+1 ≤ wordBits n) (bw : bitLength b+1 ≤ wordBits n)
    (fit : cells a+cells b ≤ k) (room : state.live+k ≤ capacity n)
    (i : Fin (table b).length) (j : Fin (2*p')) :
    let data := pairPayload a b aw bw fit
    let index := Fin.castLE fit (finSumFinEquiv (Sum.inr (cell b i j)))
    ((state.push room data).read (state.newCell room data index)).val = ((table b).get i)[j] := by
  dsimp only
  rw [State.read_new, pair_right]
  simp only [payload, cell, encode_exact, Equiv.symm_apply_apply]

end
end PESS.ConcreteAllocatorCounters
