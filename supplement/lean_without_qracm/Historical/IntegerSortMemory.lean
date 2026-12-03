import Historical.IntegerPhaseMemory
import Historical.IntegerShortWork

/-! Upper bounds for the list cells in merge-sort temporaries and in each
two-sided balanced short-relation join. Mask and sign payloads are counted
explicitly below. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerShortWork IntegerHeadlineBudget IntegerHeadlineThreshold
open PESSProof.Dictionary PivotAccess

variable {A : Type*}

/-- Count a cell for each freshly consed list node of this very merge. -/
def mergeNodes (le : A → A → Bool) : List A → List A → ℕ
  | [],_ | _,[] => 0
  | x::xs,y::ys =>
    if le x y then mergeNodes le xs (y::ys)+1 else mergeNodes le (x::xs) ys+1

theorem merge_nodes_eq (le : A → A → Bool) (xs ys : List A) :
    2*mergeNodes le xs ys=(SortCost.mergeWithCost le xs ys).2 := by
  induction xs generalizing ys with
  | nil => simp [mergeNodes,SortCost.mergeWithCost]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeNodes,SortCost.mergeWithCost]
    | cons y ys ihy =>
      simp only [mergeNodes,SortCost.mergeWithCost]
      split
      · simp [Nat.mul_add,ih]
      · simp [Nat.mul_add,ihy]

/-- Count both split inputs (even if the implementation shares a tail) and
every newly consed output node across *all* recursive calls. The record held
in a list cell is a reference to the original decorated entry. -/
def sortNodes (le : A → A → Bool) (xs : List A) : ℕ :=
  if _h : xs.length ≤ 1 then 0 else
    let m := (xs.length+1)/2
    let l := xs.take m
    let r := xs.drop m
    sortNodes le l+sortNodes le r+l.length+r.length+
      mergeNodes le (SortCost.sortWithCost le l).1 (SortCost.sortWithCost le r).1
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; all_goals omega

theorem sort_nodes_le (le : A → A → Bool) (xs : List A) :
    sortNodes le xs ≤ (SortCost.sortWithCost le xs).2 := by
  rw [sortNodes, SortCost.sortWithCost]
  split_ifs with small
  · exact le_rfl
  · dsimp only
    let l := xs.take ((xs.length+1)/2)
    let r := xs.drop ((xs.length+1)/2)
    have hl := sort_nodes_le le l
    have hr := sort_nodes_le le r
    have hn := merge_nodes_eq le (SortCost.sortWithCost le l).1 (SortCost.sortWithCost le r).1
    have len : l.length+r.length=xs.length := by simp only [l,r,List.length_take,List.length_drop]; omega
    change sortNodes le l+sortNodes le r+l.length+r.length+mergeNodes le (SortCost.sortWithCost le l).1 (SortCost.sortWithCost le r).1 ≤
      (SortCost.sortWithCost le l).2+(SortCost.sortWithCost le r).2+(SortCost.mergeWithCost le (SortCost.sortWithCost le l).1 (SortCost.sortWithCost le r).1).2+3*xs.length
    omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; all_goals omega

theorem terminal_sort_cells (ws : List ℕ) (xs : List Mask) :
    let raw := (decorate ws xs).1
    sortNodes byKey raw+3*raw.length ≤ (5*(xs.length.log2+1)+3)*xs.length := by
  dsimp only
  have h := (sort_nodes_le byKey (decorate ws xs).1).trans (SortCost.sort_work_bound ..)
  simp only [decorate_value,List.length_map] at h ⊢
  nlinarith

/-- Cell count of the generated sign words including their list spine and
all their signs, even when suffix sharing could reduce allocations. -/
def signCells (xs : List Word) := (xs.map fun x=>x.length+1).sum

theorem signs_layout (h d : ℕ) : signCells (gen h d).1=(h+1)*(boundedSigns h d).length := by
  rw [gen_value]
  let xs := boundedSigns h d
  have all (ls : List Word) (width : ∀ x∈ls,x.length=h) : signCells ls=(h+1)*ls.length := by
    induction ls with
    | nil => simp [signCells]
    | cons x ls ih =>
      have hd := width x (by simp)
      have tl := ih (fun y hy=>width y (by simp [hy]))
      simp only [signCells,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
      omega
  exact all xs (fun x hx => ((mem_boundedSigns _ _ _).mp hx).1)

theorem short_index_words (ws : List ℕ) (s off : ℕ) (ls : List Word) :
    trieWords (IntegerShortWork.build ws s off ls).1 ≤ ((2*s).size+2)*ls.length := by
  induction ls generalizing off with
  | nil => simp [IntegerShortWork.build,trieWords]
  | cons x xs ih =>
    have hb := ih (off+1)
    have hi := insert_words (2*s).size (IntegerShortWork.key s (signed ws x).1) (off:ℤ)
      (IntegerShortWork.build ws s (off+1) xs).1
    simp only [IntegerShortWork.build,List.length_cons,Nat.mul_succ]
    omega

/-- Both generated lists, their filtered spines, both tables of handles,
and both search tries, even when the first join succeeds. -/
def cutWords (ws : List ℕ) (d t : ℕ) :=
  let (lw,rw) := cut t ws
  let ls := (gen lw.length d).1
  let rs := (gen rw.length d).1
  let ln := (nonzero ls).1
  let rn := (nonzero rs).1
  signCells ls+signCells rs+ln.length+rn.length+ln.length+ls.length+
    trieWords (IntegerShortWork.build lw lw.sum 0 ln).1+
    trieWords (IntegerShortWork.build lw lw.sum 0 ls).1

theorem cut_words_bound (ws : List ℕ) (d t : ℕ) :
    cutWords ws d t ≤ (ws.length+(2*(cut t ws).1.sum).size+5)*cutTreeBudget ws d t := by
  let l := (cut t ws).1
  let r := (cut t ws).2
  let ls := boundedSigns l.length d
  let rs := boundedSigns r.length d
  let ln := nz ls
  let rn := nz rs
  let H := (2*l.sum).size
  have wh := cut_widths ws t
  have dim : l.length+r.length=ws.length := by dsimp only [l,r]; omega
  have hb := short_index_words l l.sum 0 ln
  have hc := short_index_words l l.sum 0 ls
  dsimp only [cutWords]
  rw [signs_layout,signs_layout,gen_value,gen_value,nonzero_value,nonzero_value]
  change (l.length+1)*ls.length+(r.length+1)*rs.length+ln.length+rn.length+ln.length+ls.length+
    trieWords (IntegerShortWork.build l l.sum 0 ln).1+
    trieWords (IntegerShortWork.build l l.sum 0 ls).1 ≤
    (ws.length+H+5)*(ln.length+rs.length+ls.length+rn.length)
  change _ ≤ (H+2)*ln.length at hb
  change _ ≤ (H+2)*ls.length at hc
  rw [←dim]
  nlinarith only [hb,hc,Nat.zero_le (r.length*ls.length),Nat.zero_le (l.length*rs.length),
    Nat.zero_le ((l.length+r.length)*ln.length),Nat.zero_le ((l.length+r.length)*rn.length),
    Nat.zero_le (H*rs.length),Nat.zero_le (H*rn.length)]

theorem short_cut_cells (n : ℕ) (ws : List ℕ) (t : ℕ) (within : ws.length≤2*budgetBits n) :
    cutWords ws (radius ws.length) t ≤
      (ws.length+(2*(cut t ws).1.sum).size+5)*4*2^budgetBits n := by
  rw [Nat.mul_assoc]
  exact (cut_words_bound ..).trans (Nat.mul_le_mul_left _ (integer_headline_parameters n ws t within).2.2.2.1)

end PESS.IntegerPhaseMemory
