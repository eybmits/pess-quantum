import Analysis.ConcreteAllocatorRetained

/-! Allowances for copying the selected row tries and packed sort records.
The retained representation accesses only initialized ordinary words. -/
namespace PESS.ConcreteAllocatorPackingCosts
open IntegerRunResources IntegerHeadlinePrimary PivotAccess IntegerHeadlineBuckets

private theorem sumKey_exact (ws : List ℕ) (x : Mask) (fits : x.length ≤ ws.length) :
    (sumKey ws x).2 = x.length+1 := by
  induction x generalizing ws with
  | nil => cases ws <;> rfl
  | cons bit tail ih =>
    cases ws with
    | nil => simp at fits
    | cons weight ws =>
      have later : tail.length ≤ ws.length := by simpa using fits
      simp [sumKey,ih ws later]

private theorem mask_setup (ws : List ℕ) (xs : List Mask) (fits : ∀ x∈xs,x.length≤ws.length) :
    (xs.map (fun x => 5*x.length+12)).sum ≤ 6*(decorate ws xs).2 := by
  induction xs with
  | nil => simp [decorate]
  | cons x tail ih =>
    have len := fits x (by simp)
    have rest := ih (fun y hy => fits y (List.mem_cons_of_mem _ hy))
    simp only [decorate,sumKey_exact ws x len,List.map_cons,List.sum_cons]
    omega

/-- The mask packing/unpacking and four retained words per candidate, plus
at most two key reads per counted merge operation. -/
def sortSurcharge (ws : List ℕ) (xs : List Mask) : ℕ :=
  (xs.map (fun x => 5*x.length+12)).sum + 2*(SortCost.sortWithCost byKey (decorate ws xs).1).2

theorem sort_surcharge_paid (ws : List ℕ) (xs : List Mask) (fits : ∀ x∈xs,x.length≤ws.length) :
    sortSurcharge ws xs ≤ 6*(terminal ws xs).2 := by
  have setup := mask_setup ws xs fits
  simp only [sortSurcharge,terminal]
  omega

/-- The two cached trie layouts include their direct placement, descriptor
fields, and the extra traversal needed to cache both subtree sizes. -/
def trieSurcharge (row : Row) : ℕ := 13*(trieWords row.primary.t+trieWords row.secondary)+16

theorem trie_surcharge_paid (ws : List ℕ) (r : ℕ) (xs : List Mask) :
    trieSurcharge (prepareRow ws r xs).1 ≤ 32*(prepareRow ws r xs).2 := by
  have charge := ConcreteAllocatorRetained.row_setup_charge ws r xs
  have exactCharge : 11*(trieWords (prepareRow ws r xs).1.primary.t+trieWords (prepareRow ws r xs).1.secondary)+4 ≤
      15*(prepareRow ws r xs).2 := charge
  have one : 1≤(prepareRow ws r xs).2 := by simp [prepareRow]
  unfold trieSurcharge
  omega

end PESS.ConcreteAllocatorPackingCosts
