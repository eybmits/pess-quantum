import Historical.ResidueBuckets

/-! The second-prime truncation hypotheses from the original pivot words.
They do not require any prior bound on a set of competitor values. -/
namespace PESS.ResidueBounds
open PivotAccess PaperBirthday ResidueBuckets PESSProof.Integer

private theorem size (key : Mask → ℤ) (xs : List Mask) :
    (representativeTable key xs).size ≤ xs.length := by
  induction xs with
  | nil => simp [representativeTable]
  | cons x xs ih =>
    exact (Std.TreeMap.size_insert_le (t:=representativeTable key xs) (k:=key x) (v:=x)).trans (Nat.succ_le_succ ih)

theorem population (ws : List ℕ) (xs : List Mask) (v : ℤ) :
    (others (index ws xs) v).card ≤ xs.length := by
  let idx := index ws xs
  have H : (others idx v).card ≤ idx.entries.keys.toFinset.card := Finset.card_le_card (Finset.erase_subset ..)
  rw [List.toFinset_card_of_nodup (Std.TreeMap.nodup_keys), Std.TreeMap.length_keys] at H
  exact H.trans (size _ xs)

private theorem ranged (ws : List ℕ) (xs : List Mask) {v : ℤ}
    (hv : v∈representativeTable (pivotKey ws) xs) : 0≤v ∧ v≤ws.sum := by
  induction xs with
  | nil => simp [representativeTable] at hv
  | cons x xs ih =>
    rw [representativeTable,Std.TreeMap.mem_insert] at hv
    rcases hv with eq|old
    · have h : pivotKey ws x = v := by simpa using eq
      rw [←h,pivotKey]
      exact ⟨by positivity,by exact_mod_cast selectedSum_le ws x⟩
    · exact ih old

theorem bits (ws : List ℕ) (xs : List Mask) {v : ℤ} (hv : v∈(index ws xs).entries.keys)
    {u : ℤ} (hu : u∈others (index ws xs) v) : (v-u).natAbs < 2^ws.sum.size := by
  have vbound := ranged ws xs (Std.TreeMap.mem_keys.mp hv)
  have ubound := ranged ws xs (Std.TreeMap.mem_keys.mp (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2))
  exact Nat.lt_of_le_of_lt (by omega : (v-u).natAbs ≤ ws.sum) (Nat.lt_size_self _)
end PESS.ResidueBounds
