import PESS.CompactMeasuredExecution
import PESS.CompactPreprocessing

/-! A ternary left table can contain repeated residues. A target search needs
one stored representative, including when distinct signed words have equal
keys. The same fixed binary-search loop has this property on sorted tables. -/
namespace PESS.WindowCappedLookup
open FixedLookup SortedDictionary

private theorem search_key {N : ℕ} (table : Fin N → ℤ) (target : ℤ)
    (lo len : ℕ) (bound : lo+len≤N) (i : Fin N)
    (found : (search table target lo len bound).index=some i) : table i=target := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    by_cases hn : len=0
    · simp [search,hn] at found
    rw [search,dite_eq_right hn] at found
    dsimp only at found
    split_ifs at found with eq lt
    · exact (congrArg table (Option.some.inj found)).symm.trans eq.symm
    · exact ih _ (Nat.div_lt_self (by omega) (by decide)) _ _ found
    · exact ih _ (by omega) _ _ found

private theorem search_complete {N : ℕ} (table : Fin N → ℤ) (sorted : Monotone table) (target : ℤ)
    (lo len : ℕ) (bound : lo+len≤N) (j : Fin N)
    (lower : lo≤j.val) (upper : j.val<lo+len) (key : table j=target) :
    ∃ i, (search table target lo len bound).index=some i := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    have hn : len≠0 := by omega
    rw [search,dite_eq_right hn]
    dsimp only
    let mid : Fin N := ⟨lo+len/2,by omega⟩
    split_ifs with eq lt
    · exact ⟨_,rfl⟩
    · have smaller : j<mid := by
        by_contra! bad
        have order := sorted bad
        change table mid≤table j at order
        exact (not_lt_of_ge (key ▸ order)) lt
      exact ih (len/2) (Nat.div_lt_self (by omega) (by decide)) _ _ lower smaller
    · have larger : mid<j := by
        by_contra! bad
        have order := sorted bad
        change table j≤table mid at order
        exact eq (le_antisymm (key ▸ order) (le_of_not_gt lt))
      have lo' : lo+len/2+1≤j.val := larger
      exact ih _ (by omega) _ _ lo' (by omega)

theorem representative {X : Type*} (key : X → ℤ) (xs : List X) (x : X) (mem : x∈xs) :
    ∃y, SortedDictionary.lookup key (prepare key xs) (key x)=some y ∧ key y=key x := by
  let tab := prepare key xs
  let f := tableKey key tab
  have mono : Monotone f := by
    intro i j le
    rcases lt_or_eq_of_le le with he|he
    · exact (sorted_keys key xs).rel_get_of_lt he
    · rw [he]
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((sorted_perm key xs).mem_iff.mpr mem)
  let source : Fin tab.data.size := ⟨j.val,by simp [tab,prepare]⟩
  have atkey : f source=key x := congrArg key hj
  obtain ⟨i,hit⟩ := search_complete f mono (key x) 0 tab.data.size (by omega) source
    (Nat.zero_le _) (by simp) atkey
  refine ⟨tab.data[i],?_,search_key f (key x) 0 tab.data.size (by omega) i hit⟩
  change (FixedLookup.lookup f (key x)).index.map _ = _
  rw [show (FixedLookup.lookup f (key x)).index=some i from hit]
  rfl

theorem representative_sound {X : Type*} (key : X → ℤ) (tab : Prepared X) (t : ℤ)
    (x : X) (h : SortedDictionary.lookup key tab t=some x) : key x=t := by
  obtain ⟨i,hi,eq⟩ := Option.map_eq_some_iff.mp h
  subst x
  exact search_key (tableKey key tab) t 0 _ (by omega) i hi

end PESS.WindowCappedLookup
