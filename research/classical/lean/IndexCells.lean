import IndexedTree

/-!
Cumulative allocation counts for persistent trie paths and generated word
lists. A cons, a trie node, a probe record, and a word or pair record each
occupy one cell of their respective kinds. Reusing an old subtree or bucket
tail does not allocate its cells again.
-/
namespace PESS.ClassicalTree.Execution
set_option maxHeartbeats 600000
namespace Generation

/-- Count a word and a list cell for each new list element. Concatenation
copies only the list cells of its left operand. In the two-sign branch the
recursive list with reduced support is shared. -/
def cells : ℕ → ℕ → ℕ
  | 0,_ => 2
  | n+1,0 => cells n 0 + 2*(enumerate n 0).words.length
  | n+1,b+1 =>
      let a := (enumerate n (b+1)).words.length
      let d := (enumerate n b).words.length
      cells n (b+1) + cells n b + (2*(a+2*d) + (a+d))

theorem cells_le (n b : ℕ) : cells n b ≤ 2*(enumerate n b).steps := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    cases b with
    | zero =>
      rw [cells,enumerate]
      dsimp only
      have := ih 0
      omega
    | succ b =>
      rw [cells,enumerate]
      dsimp only
      have ha := ih b
      have hb := ih (b+1)
      omega

end Generation

namespace Index

variable {X Y : Type}
namespace Trie

/-- Retained node and bucket cell count. -/
def cells : Trie Y → ℕ
  | nil => 0
  | node ys l r => 1 + ys.length + cells l + cells r

/-- Each visited node is rebuilt, and the final bucket gets one new cons. -/
theorem put_cells (y : Y) (k : List Bool) (t : Trie Y) :
    (put y k t).data.cells ≤ t.cells + (k.length+2) := by
  induction k generalizing t with
  | nil =>
    cases t <;> simp only [put,bucket,left,right,cells,List.length_cons,List.length_nil] <;> omega
  | cons b k ih =>
    have hl := ih t.left
    have hr := ih t.right
    cases t <;> cases b <;>
      simp only [put,bucket,left,right,cells,List.length_cons,List.length_nil] at * <;> omega

/-- Cumulative fresh path nodes and new bucket cells. -/
def pathCells (n : ℕ) (ys : List Y) := ys.length*(n+2) + ys.length

theorem index_cells (n : ℕ) (value : Y → ℤ) (ys : List Y) :
    (index n value ys).data.cells ≤ pathCells n ys := by
  induction ys with
  | nil => simp [index,cells,pathCells]
  | cons y ys ih =>
    rw [index]
    apply (put_cells _ _ _).trans
    rw [code_length]
    unfold pathCells at *
    rw [List.length_cons, Nat.succ_mul]
    omega

end Trie

/-- Key bit lists for insertion and lookup, fresh paths including the final
bucket cell and one probe record per left key. -/
def indexCells (n : ℕ) (xs : List X) (ys : List Y) :=
  (xs.length+ys.length)*(n+1) + Trie.pathCells n ys + xs.length

theorem indexCells_le (n : ℕ) (xs : List X) (ys : List Y) :
    indexCells n xs ys ≤ 2*((xs.length+ys.length)*(n+2)) := by
  unfold indexCells Trie.pathCells
  simp only [Nat.mul_succ, Nat.add_mul]
  omega

/-- Allocate a pair and an emitted list cell per match and copy the list
cell once into the append result. Only a non-overfull list is filtered. -/
def matchCells (C : ℕ) (test : X × Y → Bool) (zs : List (X × Y)) :=
  3*zs.length + if zs.length ≤ C then (zs.filter test).length else 0

theorem matchCells_le (C : ℕ) (test : X × Y → Bool) (zs : List (X × Y)) :
    matchCells C test zs ≤ 4*zs.length := by
  have hh : (zs.filter test).length ≤ zs.length := List.length_filter_le _ _
  unfold matchCells
  split <;> omega

theorem stream_cells (n C : ℕ) (key : X → ℤ) (value : Y → ℤ)
    (test : X × Y → Bool) (xs : List X) (ys : List Y) :
    let z := stream n (C+1) key value xs ys
    indexCells n xs ys + matchCells C test z.data ≤ 4*z.ticks := by
  dsimp only
  rw [stream_ticks]
  have hi := indexCells_le n xs ys
  have hm := matchCells_le C test (stream n (C+1) key value xs ys).data
  omega

end Index
end PESS.ClassicalTree.Execution

#print axioms PESS.ClassicalTree.Execution.Generation.cells_le
#print axioms PESS.ClassicalTree.Execution.Index.Trie.put_cells
#print axioms PESS.ClassicalTree.Execution.Index.Trie.index_cells
#print axioms PESS.ClassicalTree.Execution.Index.indexCells_le
#print axioms PESS.ClassicalTree.Execution.Index.matchCells_le
#print axioms PESS.ClassicalTree.Execution.Index.stream_cells
