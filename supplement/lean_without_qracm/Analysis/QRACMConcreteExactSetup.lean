import Analysis.QRACMConcreteOrderedCapture

/-! Counted construction of an exact captured pivot row directly from its
bounded enumeration, using the existing trie and keys sort. -/
namespace PESS.QRACMConcreteExactSetup

open PivotAccess QRACMConcreteCapturedWords
open IntegerHeadlinePrimary

set_option maxHeartbeats 1500000

noncomputable section

private def recoverEntries (p : Prepared) : List ℤ → List (ℤ × Mask) × ℕ
  | [] => ([],1)
  | k::ks =>
    let hit := lookup p k
    let rest := recoverEntries p ks
    let out := match hit.1 with
      | none => rest.1
      | some x => (k,x)::rest.1
    (out,hit.2+rest.2+2)

private theorem recover_eq (p : Prepared) (ks : List ℤ) :
    (recoverEntries p ks).1=ks.filterMap (fun k => ((lookup p k).1).map (fun x => (k,x))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [recoverEntries, List.filterMap_cons,ih]
    cases (lookup p k).1 <;> rfl

private theorem recover_work (ws : List ℕ) (xs : List Mask) (ks : List ℤ) :
    (recoverEntries (IntegerHeadlinePrimary.prepare ws xs).1 ks).2≤(ws.sum.size+7)*ks.length+1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have work := lookup_work ws xs k
    simp only [recoverEntries,List.length_cons,Nat.mul_succ]
    omega

private theorem recover_toList (t : Std.TreeMap ℤ Mask) :
    t.keys.filterMap (fun k => t[k]?.map (fun x => (k,x)))=t.toList := by
  have list (ls : List (ℤ × Mask)) (h : ∀ a∈ls,t[a.1]?=some a.2) :
      (ls.map Prod.fst).filterMap (fun k => t[k]?.map (fun x => (k,x)))=ls := by
    induction ls with
    | nil => rfl
    | cons hd ls ih =>
      have head := h hd (by simp)
      have tail := ih (fun a ha => h a (by simp [ha]))
      cases hd with
      | mk k x =>
        simp only [List.map_cons,List.filterMap_cons,head,Option.map_some,tail]
  rw [← Std.TreeMap.map_fst_toList_eq_keys]
  apply list
  intro a ha
  exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ha

def entries (ws : List ℕ) (xs : List Mask) : List (ℤ × Mask) × ℕ :=
  let primary := IntegerHeadlinePrimary.prepare ws xs
  let names := keys ws xs
  let words := recoverEntries primary.1 names.1
  (words.1,primary.2+names.2+words.2)

theorem entries_eq (ws : List ℕ) (xs : List Mask) :
    (entries ws xs).1=(index ws xs).entries.toList := by
  simp only [entries,recover_eq,lookup_eq,keys_eq,recover_toList]

private theorem representative_member (ws : List ℕ) (xs : List Mask) (k : ℤ) (x : Mask)
    (h : (index ws xs).entries[k]?=some x) : x∈xs := by
  change (PaperBirthday.representativeTable (pivotKey ws) xs)[k]?=some x at h
  induction xs with
  | nil => simp [PaperBirthday.representativeTable] at h
  | cons y ys ih =>
    rw [PaperBirthday.representativeTable,Std.TreeMap.getElem?_insert] at h
    split at h
    · exact Option.some.inj h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def work (ws : List ℕ) (xs : List Mask) : ℕ :=
  let e := entries ws xs
  e.2+(QRACMConcreteCapturedWords.prepare e.1).work

/-- The extra exact row setup is linear in mask lengths and logarithmic
in the bounded enumeration size per entry. -/
theorem work_bound (ws : List ℕ) (xs : List Mask)
    (shape : ∀ x∈xs,x.length≤ws.length) :
    work ws xs≤(5*ws.length+2*ws.sum.size+5*(xs.length.log2+1)+21)*xs.length+
      ws.length+ws.sum.size+4 := by
  have a := prepare_work ws xs
  have b := keys_work ws xs
  have c := recover_work ws xs (keys ws xs).1
  have cap := IntegerRunResources.keys_length_le ws xs
  have h : (entries ws xs).1.length≤xs.length := by
    rw [entries_eq,Std.TreeMap.length_toList,←Std.TreeMap.length_keys,←keys_eq]
    exact cap
  have widths (kv : ℤ × Mask) (mem : kv∈(entries ws xs).1) : kv.2.length≤ws.length := by
    rw [entries_eq] at mem
    exact shape _ (representative_member ws xs _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem))
  have cost := QRACMConcreteCapturedWords.work (entries ws xs).1 ws.length widths
  have cc := c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) 1)
  have dd := cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 2)
  change (IntegerHeadlinePrimary.prepare ws xs).2+(keys ws xs).2+
    (recoverEntries (IntegerHeadlinePrimary.prepare ws xs).1 (keys ws xs).1).2+
    (QRACMConcreteCapturedWords.prepare (entries ws xs).1).work≤_
  nlinarith only [a,b,cc,dd]

/-- The prepared exact lookup uses the counted streams and vectors. -/
def code {n : ℕ} (ws : List ℕ) (xs : List Mask) (w : ℕ) (target : Fin n) :
    SignedKeyWordProgram.Code w n :=
  let bank := QRACMConcreteCapturedWords.prepare (entries ws xs).1
  QRACMConcretePivotWord.codeFromTables w bank.keys bank.payloads target

theorem code_eq {n : ℕ} (ws : List ℕ) (xs : List Mask) (w : ℕ) (target : Fin n) :
    code ws xs w target=QRACMConcretePivotWord.code (index ws xs) w target :=
  QRACMConcreteOrderedCapture.prepare_eq _ _ (entries_eq ws xs).symm target

open QRACMConcretePivotRows

def packedEntries {t : ℕ} (ws : List ℕ) (rows : Fin t → List Mask) : List (ℤ × Mask) :=
  (List.finRange t).flatMap fun i =>
    ((entries ws (rows i)).1.map fun x => (packedKey ws.sum i x.1,x.2))

theorem packed_entries_eq {t : ℕ} (ws : List ℕ) (rows : Fin t → List Mask) :
    packedEntries ws rows=QRACMConcretePivotRows.entries ws.sum (fun i => PivotAccess.index ws (rows i)) := by
  simp only [packedEntries,QRACMConcretePivotRows.entries,entries_eq]

/-- The combined immutable exact bank comes from the counted primary row
construction for each bounded enumeration, without ordinary tree copies. -/
def codeRows {t w n : ℕ} (ws : List ℕ) (rows : Fin t → List Mask) (slot query : Fin n) :
    SignedKeyWordProgram.Code w n :=
  QRACMConcreteOrderedCapture.codeFromEntries ws.sum (packedEntries ws rows) slot query

theorem codeRows_eq {t w n : ℕ} (ws : List ℕ) (rows : Fin t → List Mask)
    (range : QRACMConcreteOrderedCapture.Range ws.sum (fun i => PivotAccess.index ws (rows i)))
    (slot query : Fin n) :
    codeRows (w:=w) ws rows slot query=rowCode (w:=w) ws.sum (fun i => PivotAccess.index ws (rows i)) slot query := by
  rw [← QRACMConcreteOrderedCapture.code_eq ws.sum (fun i => PivotAccess.index ws (rows i)) range]
  simp only [codeRows,QRACMConcreteOrderedCapture.code,packed_entries_eq]

def primaryWork {t : ℕ} (ws : List ℕ) (rows : Fin t → List Mask) : ℕ := ∑ i, (entries ws (rows i)).2

theorem primary_work {t : ℕ} (ws : List ℕ) (rows : Fin t → List Mask) (cap : ℕ)
    (shape : ∀ i x, x∈rows i → x.length≤ws.length) (counts : ∀ i, (rows i).length≤cap) :
    primaryWork ws rows≤t*((5*ws.length+2*ws.sum.size+5*(cap.log2+1)+21)*cap+ws.length+ws.sum.size+4) := by
  classical
  unfold primaryWork
  calc
    _ ≤ ∑ _i : Fin t, ((5*ws.length+2*ws.sum.size+5*(cap.log2+1)+21)*cap+ws.length+ws.sum.size+4) := by
      apply Finset.sum_le_sum
      intro i _
      have prep := work_bound ws (rows i) (shape i)
      have onlyEntries : (entries ws (rows i)).2≤work ws (rows i) := Nat.le_add_right ..
      have bound := counts i
      have log : (rows i).length.log2≤cap.log2 := by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) bound)
      apply (onlyEntries.trans prep).trans
      gcongr
    _ = _ := by simp

end
end PESS.QRACMConcreteExactSetup
