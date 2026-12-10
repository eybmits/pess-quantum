import Analysis.QRACMConcreteSecondaryRows

/-! Counted second-prime grouping through the same bounded ordinary
residue trie used by the measured dictionary. -/
namespace PESS.QRACMConcreteSecondarySetup

open PivotAccess QRACMConcreteSecondaryRows IntegerHeadlineBuckets

set_option maxHeartbeats 1500000

noncomputable section

private def indexWork (v : ℤ) : List ℤ → ℕ × ℕ
  | [] => (0,1)
  | u::us => if v==u then (0,2) else
    let tail := indexWork v us
    (tail.1+1,tail.2+2)

private theorem index_eq (v : ℤ) (xs : List ℤ) : (indexWork v xs).1=xs.idxOf v := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    by_cases same : u=v
    · subst u
      simp [indexWork]
    · simp [indexWork,ih,List.idxOf_cons_ne _ same,Ne.symm same]

private theorem index_bound (v : ℤ) (xs : List ℤ) : (indexWork v xs).2≤2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [indexWork,List.length_cons]; split <;> omega

private def convert (r cap : ℕ) (trie : Trie) : List (ℤ × Mask) → List (ℤ × Mask) × ℕ
  | [] => ([],1)
  | x::xs =>
    let c := follow r.size (address r x.1) trie
    let tail := convert r cap trie xs
    if c.1.1≤cap then
      let k := indexWork x.1 c.1.2
      ((coord r cap x.1 k.1,x.2)::tail.1,c.2+k.2+tail.2+4)
    else (tail.1,c.2+tail.2+2)

private theorem convert_value (r cap : ℕ) (trie : Trie) (xs : List (ℤ × Mask)) :
    (convert r cap trie xs).1=xs.filterMap (fun x =>
      let c := (follow r.size (address r x.1) trie).1
      if c.1≤cap then some (coord r cap x.1 (c.2.idxOf x.1),x.2) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [convert,List.filterMap_cons,ih,index_eq]
    split <;> rfl

def entries (r cap : ℕ) (xs : List (ℤ × Mask)) : List (ℤ × Mask) × ℕ :=
  let t := compile r (xs.map Prod.fst) .empty
  let es := convert r cap t.1 xs
  (es.1,t.2+es.2)

/-- The measured trie groups use the reference dictionary's original
bucket order and reject the same oversized buckets. -/
theorem entries_eq (row : ExactIndex) (r cap : ℕ) (primePos : 0<r) :
    (entries r cap row.entries.toList).1=QRACMConcreteSecondaryRows.entries row r cap := by
  simp only [entries,convert_value,Std.TreeMap.map_fst_toList_eq_keys,prepared_contents r primePos]
  exact (entries_via_payload row r cap).symm

private theorem convert_work (r cap : ℕ) (hr : 0<r) (ks : List ℤ) (xs : List (ℤ × Mask)) :
    (convert r cap (compile r ks .empty).1 xs).2≤(r.size+2*cap+6)*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let trie := (compile r ks .empty).1
    let c := follow r.size (address r x.1) trie
    have read : c.2=r.size+1 := follow_work ..
    have count : c.1.2.length=c.1.1 := by rw [show c.1=_ from prepared_contents r hr x.1 ks]; simp
    change (if c.1.1≤cap then
      ((coord r cap x.1 (indexWork x.1 c.1.2).1,x.2)::(convert r cap trie xs).1,
        c.2+(indexWork x.1 c.1.2).2+(convert r cap trie xs).2+4)
      else ((convert r cap trie xs).1,c.2+(convert r cap trie xs).2+2)).2≤_
    change (convert r cap trie xs).2≤_ at ih
    by_cases h : c.1.1≤cap
    · rw [ite_eq_left h]
      have rank := index_bound x.1 c.1.2
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_cons,Nat.mul_succ]
      omega

/-- One measured residue-trie construction and one bounded scan per
input record. No rejected oversized bucket is traversed. -/
theorem work_bound (r cap : ℕ) (hr : 0<r) (xs : List (ℤ × Mask)) :
    (entries r cap xs).2≤(2*r.size+2*cap+8)*xs.length+1 := by
  have t := compile_work r (xs.map Prod.fst) .empty
  have e := convert_work r cap hr (xs.map Prod.fst) xs
  rw [List.length_map] at t
  change (compile r (xs.map Prod.fst) .empty).2+(convert r cap (compile r (xs.map Prod.fst) .empty).1 xs).2≤_
  nlinarith only [t,e]

def sorted (r cap : ℕ) (xs : List (ℤ × Mask)) : List (ℤ × Mask) × ℕ :=
  let grouped := entries r cap xs
  let records := SortCost.sortWithCost (fun x y : ℤ × Mask => decide (x.1≤y.1)) grouped.1
  (records.1,grouped.2+records.2)

/-- The measured sort supplies the same ordered records as the reference
secondary tree without constructing that tree. -/
theorem sorted_eq (row : ExactIndex) (r cap : ℕ) (hr : 0<r) :
    (sorted r cap row.entries.toList).1=(secondary row r cap).entries.toList := by
  let es := QRACMConcreteSecondaryRows.entries row r cap
  let ys := SortedDictionary.sorted (Prod.fst : ℤ × Mask → ℤ) es
  let t := (secondary row r cap).entries
  let R := fun a b : ℤ × Mask => a.1<b.1
  let : Std.Antisymm R := ⟨fun a b ab ba => (lt_asymm ab ba).elim⟩
  let : Std.Irrefl R := ⟨fun a => lt_irrefl a.1⟩
  have distinct := entries_pairwise row r cap
  have different : es.Pairwise (fun a b => ¬compare a.1 b.1=.eq) := by
    simpa only [Int.compare_eq_eq] using distinct
  have kt : (es.map Prod.fst).Nodup := List.pairwise_map.mpr distinct
  have ky : (ys.map Prod.fst).Nodup := ((SortedDictionary.sorted_perm _ es).map _).nodup_iff.mpr kt
  have dy : ys.Pairwise (fun a b => a.1≠b.1) := List.pairwise_map.mp ky
  have sy : ys.Pairwise R := ((SortedDictionary.sorted_keys _ es).and dy).imp
    (fun h => lt_of_le_of_ne h.1 h.2)
  have st : t.toList.Pairwise R := by
    simpa only [R,Int.compare_eq_lt] using (Std.TreeMap.ordered_keys_toList (t:=t))
  suffices ys=t.toList by
    simpa only [sorted,SortCost.sort_output,entries_eq row r cap hr,ys,es,t,SortedDictionary.sorted] using this
  apply List.Perm.eq_of_pairwise' sy st
  apply (List.perm_ext_iff_of_nodup sy.nodup st.nodup).mpr
  rintro ⟨k,x⟩
  rw [(SortedDictionary.sorted_perm _ es).mem_iff,Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hm
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) different hm
  · intro get
    have sel := Std.TreeMap.mem_ofList.mp ((Std.TreeMap.getElem?_eq_some_iff.mp get).1)
    rw [List.contains_iff_mem] at sel
    obtain ⟨⟨j,y⟩,seen,eq⟩ := List.mem_map.mp sel
    change j=k at eq
    subst j
    have hit : t[k]?=some y := Std.TreeMap.getElem?_ofList_of_mem (by simp) different seen
    obtain rfl := Option.some.inj (get.symm.trans hit)
    exact seen

/-- Charge construction and sorting of the ordered residue row, including
all rejected rows. The sorting depth uses the bounded input length. -/
theorem sorted_work (r cap : ℕ) (hr : 0<r) (xs : List (ℤ × Mask)) :
    (sorted r cap xs).2≤(2*r.size+2*cap+8+5*(xs.length.log2+1))*xs.length+1 := by
  let grouped := (entries r cap xs).1
  have m : grouped.length≤xs.length := by
    simp only [grouped,entries,convert_value]
    exact List.length_filterMap_le ..
  have l : grouped.length.log2≤xs.length.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) m)
  have hs := SortCost.sort_work_bound (fun x y : ℤ × Mask => decide (x.1≤y.1)) grouped
  have equal := work_bound r cap hr xs
  have ss := hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right l 1)) m)
  change (entries r cap xs).2+(SortCost.sortWithCost (fun x y : ℤ × Mask => decide (x.1≤y.1)) grouped).2≤_
  rw [Nat.add_mul]
  omega

open QRACMConcretePivotRows TableWordProgram

/-- Flatten the ordered outputs of the counted secondary row constructors. -/
def orderedFromPrimary {t : ℕ} (rows : Fin t → List (ℤ × Mask)) (r cap : ℕ) : List (ℤ × Mask) :=
  (List.finRange t).flatMap fun i =>
    ((sorted r cap (rows i)).1.map fun x => (packedKey (r*cap-1) i x.1,x.2))

def orderedEntries {t : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) : List (ℤ × Mask) :=
  orderedFromPrimary (fun i => (rows i).entries.toList) r cap

theorem ordered_entries_eq {t : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) (hr : 0<r) :
    orderedEntries rows r cap=QRACMConcretePivotRows.entries (r*cap-1) (fun i => secondary (rows i) r cap) := by
  unfold orderedEntries orderedFromPrimary QRACMConcretePivotRows.entries
  simp only [sorted_eq _ r cap hr]

/-- The native reader refers directly to the arrays materialized by the
counted grouping and sort, and never constructs a packed reference tree. -/
def readFromPrimary {t w n : ℕ} (rows : Fin t → List (ℤ × Mask)) (r cap : ℕ) (slot target rank : Fin n) :
    SignedKeyWordProgram.Code w n :=
  let step := coordCode (w:=w) r cap target rank
  let next := QRACMConcreteOrderedCapture.codeFromEntries (r*cap-1) (orderedFromPrimary rows r cap)
    (Fin.castLE step.code.le slot) step.result
  ⟨next.out,step.code.append next.code,next.result⟩

def readCode {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) (slot target rank : Fin n) :
    SignedKeyWordProgram.Code w n :=
  readFromPrimary (fun i => (rows i).entries.toList) r cap slot target rank

theorem readCode_eq {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) (hr : 0<r)
    (slot target rank : Fin n) :
    readCode (w:=w) rows r cap slot target rank=QRACMConcreteSecondaryRows.readCode (w:=w) rows r cap slot target rank := by
  rw [← capturedReadCode_eq (w:=w) rows r cap hr]
  let step := coordCode (w:=w) r cap target rank
  exact congrArg (fun xs =>
    let next := QRACMConcreteOrderedCapture.codeFromEntries (w:=w) (r*cap-1) xs
      (Fin.castLE step.code.le slot) step.result
    (⟨next.out,step.code.append next.code,next.result⟩:SignedKeyWordProgram.Code w n))
    (ordered_entries_eq rows r cap hr)

theorem readFromPrimary_eq {t w n : ℕ} (primary : Fin t → List (ℤ × Mask)) (rows : Fin t → ExactIndex)
    (same : ∀ i, primary i=(rows i).entries.toList) (r cap : ℕ) (hr : 0<r) (slot target rank : Fin n) :
    readFromPrimary (w:=w) primary r cap slot target rank=
      QRACMConcreteSecondaryRows.readCode (w:=w) rows r cap slot target rank := by
  have shape := funext same
  subst primary
  exact readCode_eq rows r cap hr slot target rank

/-- Bound the extra grouping and sorting from the already materialized
ordinary primary records. The ordered capture pass is counted separately. -/
def groupingFromPrimary {t : ℕ} (rows : Fin t → List (ℤ × Mask)) (r cap : ℕ) : ℕ :=
  ∑ i, (sorted r cap (rows i)).2

def groupingWork {t : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) : ℕ :=
  groupingFromPrimary (fun i => (rows i).entries.toList) r cap

theorem grouping_work {t : ℕ} (rows : Fin t → ExactIndex) (r cap B : ℕ) (hr : 0<r)
    (bound : ∀ i, (rows i).entries.keys.length≤B) :
    groupingWork rows r cap≤t*((2*r.size+2*cap+8+5*(B.log2+1))*B+1) := by
  classical
  unfold groupingWork groupingFromPrimary
  calc
    _ ≤ ∑ _i : Fin t, ((2*r.size+2*cap+8+5*(B.log2+1))*B+1) := by
      apply Finset.sum_le_sum
      intro i _
      let len := (rows i).entries.toList.length
      have hl : len≤B := by simpa only [len,Std.TreeMap.length_toList,←Std.TreeMap.length_keys] using bound i
      have hlog : len.log2≤B.log2 := by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) hl)
      apply (sorted_work r cap hr (rows i).entries.toList).trans
      change (2*r.size+2*cap+8+5*(len.log2+1))*len+1≤_
      gcongr
    _ = _ := by simp

end
end PESS.QRACMConcreteSecondarySetup
