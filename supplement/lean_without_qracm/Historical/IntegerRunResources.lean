import Historical.IntegerHeadlinePrimary
import Historical.PivotAccessCost

/-! Ordinary pivot row preparation. The same enumerated masks feed the primary
index, early collision scan and secondary buckets. The operation count is the
sum returned by those algorithms. Stored size counts list cells and trie nodes
of the resulting rows, including their mask data. -/
namespace PESS.IntegerRunResources

open PivotAccess IntegerHeadlinePrimary IntegerHeadlineBuckets PaperBirthday
open CorrectionAccess CountingEncoding
open scoped BigOperators

structure Row where
  primary : Prepared
  secondary : Trie
  early : Option MaskPair

def prepareRow (ws : List ℕ) (r : ℕ) (xs : List Mask) : Row × ℕ :=
  let primary := prepare ws xs
  let early := firstPair ws primary.1 xs
  let ks := keys ws xs
  let secondary := compile r ks.1 .empty
  (⟨primary.1, secondary.1, early.1⟩,primary.2 + early.2 + ks.2 + secondary.2 + 1)

theorem early_value (ws : List ℕ) (r : ℕ) (xs : List Mask) :
    (prepareRow ws r xs).1.early = (index ws xs).early := early_eq ..

theorem lookup_value (ws : List ℕ) (r : ℕ) (hr : 0 < r) (xs : List Mask)
    (cap k : ℕ) (v : ℤ) :
    let row := (prepareRow ws r xs).1
    (lookupBoth row.primary row.secondary r cap k v).1 =
      ResidueBuckets.lookup (index ws xs) (ResidueBuckets.build r (index ws xs).entries.keys)
        r cap k v := lookupBoth_eq ws xs r cap k v hr 

theorem unique_length_le (xs : List ℤ) : (unique xs).1.length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [unique]
      split <;> simp only [List.length_cons] at * <;> omega

theorem keys_length_le (ws : List ℕ) (xs : List Mask) : (keys ws xs).1.length ≤ xs.length := by
  simpa only [keys,SortCost.sort_length,collect_value,List.length_map] using
    (unique_length_le (SortCost.sortWithCost (fun (x y : ℤ) => decide (x≤y)) (collect ws xs).1).1)

/-- Uniform per-record coefficient for a row truncated at `cap`. -/
def rowFactor (h bytes r cap : ℕ) := 4*h+2*bytes+r.size+5*(cap.log2+1)+18

theorem row_work (ws : List ℕ) (r cap : ℕ) (xs : List Mask) (hlen : xs.length ≤ cap)
    (hm : ∀ x ∈ xs, x.length ≤ ws.length) :
    (prepareRow ws r xs).2 ≤ rowFactor ws.length ws.sum.size r cap * xs.length +
      ws.length+ws.sum.size+3 := by
  have hp := prepare_work ws xs
  have he := firstPair_work ws xs xs ws.length hm
  have hk := keys_work ws xs
  have hlog : xs.length.log2 ≤ cap.log2 := by
    by_cases he : xs.length=0
    · simp [he]
    · exact (Nat.le_log2 (by omega : cap≠0)).mpr ((Nat.log2_self_le he).trans hlen)
  have hs := Nat.mul_le_mul_left (r.size+2) (keys_length_le ws xs)
  have hsort := Nat.mul_le_mul_right xs.length (show
      ws.length+5*(xs.length.log2+1)+3 ≤ ws.length+5*(cap.log2+1)+3 by omega)
  simp only [prepareRow,compile_work,rowFactor]
  nlinarith

/-- One cell per branch, one leaf cell, and one list cell per stored key.
The empty constructor carries no children or payload. -/
def trieWords : Trie → ℕ
  | .empty => 0
  | .leaf c => 1+c.2.length
  | .branch a b => 1+trieWords a+trieWords b

theorem insert_words (h k : ℕ) (x : ℤ) (t : Trie) :
    trieWords (insert h k x t).1 ≤ trieWords t + h+2 := by
  induction h generalizing k t with
  | zero => cases t <;> simp [IntegerHeadlineBuckets.insert,trieWords,add,contents] <;> omega
  | succ h ih =>
    have bound := ih (k/2) (child t (decide (k%2=0)))
    cases t <;> by_cases hk : k%2=0 <;>
      simp [IntegerHeadlineBuckets.insert,replaceChild,child,hk,trieWords] at bound ⊢ <;> omega

theorem compile_words (r : ℕ) (xs : List ℤ) (t : Trie) :
    trieWords (compile r xs t).1 ≤ trieWords t + (r.size+2)*xs.length := by
  induction xs generalizing t with
  | nil => simp [compile]
  | cons x xs ih =>
    have h := ih (insert r.size (address r x) x t).1
    have hi := insert_words r.size (address r x) x t
    simp only [compile,List.length_cons,Nat.mul_succ]
    omega

theorem install_words (ws : List ℕ) (depth off : ℕ) (xs : List Mask) :
    trieWords (install ws depth off xs).1 ≤ (depth+2)*xs.length := by
  induction xs generalizing off with
  | nil => simp [install,trieWords]
  | cons x xs ih =>
    have h := ih (off+1)
    have hi := insert_words depth (sumKey ws x).1 (off:ℤ) (install ws depth (off+1) xs).1
    simp only [install,List.length_cons,Nat.mul_succ]
    omega

/-- Conservative stored row size. The array uses a pointer per mask. The early
pair can share these masks; the bound also pays for two copies of length h. -/
def storedWords (h : ℕ) (row : Row) : ℕ :=
  trieWords row.primary.t + trieWords row.secondary + row.primary.data.size +
    (row.primary.data.toList.map List.length).sum + (2*h+8)

theorem stored_row (ws : List ℕ) (r : ℕ) (xs : List Mask)
    (hm : ∀ x ∈ xs, x.length ≤ ws.length) :
    storedWords ws.length (prepareRow ws r xs).1 ≤
      (ws.sum.size+r.size+ws.length+5)*xs.length + (2*ws.length+8) := by
  have hi := install_words ws ws.sum.size 0 xs
  have hs := (compile_words r (keys ws xs).1 .empty).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (r.size+2) (keys_length_le ws xs)) _)
  have lengths : (xs.map List.length).sum ≤ ws.length*xs.length := by
    clear hi hs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := hm x (by simp)
      have ht := ih (fun y hy => hm y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  simp only [prepareRow,storedWords,prepare,List.size_toArray,List.toList_toArray]
  simp only [trieWords,zero_add] at hs
  nlinarith

def masksAt (ws : List ℕ) (p : ℕ) [NeZero (modulus [] p)] (cap : ℕ) (j : Fin p) :=
  enumerate (pivotBins ws p j) cap

theorem mask_lengths (ws : List ℕ) (p : ℕ) (hp : 0<p) [NeZero (modulus [] p)]
    (cap : ℕ) (j : Fin p) : ∀ x ∈ masksAt ws p cap j, x.length ≤ ws.length := by
  intro x hx
  exact ((enumerate_iff ws p hp j cap x).1 hx).2.1.le

/-- Building both tries and checking the eager early collision on every sampled
pivot row. Repeated labels and unsuccessful or empty rows are charged. -/
theorem rows_work (ws : List ℕ) (p r d w : ℕ) (hp : 0<p) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    let cap := pivotCap ws.length d w
    (∑ i, (prepareRow ws r (masksAt ws p cap (tape i))).2) ≤
      t*(rowFactor ws.length ws.sum.size r cap * cap + ws.length+ws.sum.size+3) := by
  dsimp only
  apply (Finset.sum_le_sum (g := fun _ : Fin t =>
    rowFactor ws.length ws.sum.size r (pivotCap ws.length d w) * (pivotCap ws.length d w)
      +ws.length+ws.sum.size+3) (s := Finset.univ) ?_).trans_eq (by simp)
  intro i _
  exact (row_work ws r _ _ (enumeration_cap ..) (mask_lengths ws p hp _ _)).trans (by
    gcongr; exact enumeration_cap ..)

theorem rows_stored (ws : List ℕ) (p r d w : ℕ) (hp : 0<p) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    let cap := pivotCap ws.length d w
    (∑ i, storedWords ws.length (prepareRow ws r (masksAt ws p cap (tape i))).1) ≤
      t*((ws.sum.size+r.size+ws.length+5)*cap + (2*ws.length+8)) := by
  dsimp only
  apply (Finset.sum_le_sum (g := fun _ : Fin t =>
    (ws.sum.size+r.size+ws.length+5)*(pivotCap ws.length d w) + (2*ws.length+8))
    (s := Finset.univ) ?_).trans_eq (by simp)
  intro i _
  exact (stored_row ws r _ (mask_lengths ws p hp _ _)).trans (by gcongr; exact enumeration_cap ..)

end PESS.IntegerRunResources
