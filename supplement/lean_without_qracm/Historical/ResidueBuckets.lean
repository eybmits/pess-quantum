import Historical.PivotAccessFamily
import Historical.DictionarySecondPrime

/-! Secondary-prime index of the actual keys of an ordinary pivot tree.
Each dictionary slot visits its stored distinct integer keys once and
appends each key to one array, with no loop over the modulus. -/
namespace PESS.ResidueBuckets
open PivotAccess DictionarySecondPrime
abbrev Bins := Std.TreeMap ℤ (Array ℤ)

def bucket (t : Bins) (j : ℤ) := t[j]?.getD #[]

def build (r : ℕ) : List ℤ → Bins
  | [] => ∅
  | v::ls =>
    let t := build r ls
    let j := v%(r:ℤ)
    t.insert j ((bucket t j).push v)

theorem bucket_spec (r : ℕ) (xs : List ℤ) (j : ℤ) :
    (bucket (build r xs) j).toList = (xs.filter (fun u => u%(r:ℤ)=j)).reverse := by
  induction xs with
  | nil => simp [bucket,build]
  | cons v ls ih =>
    by_cases eq : v%(r:ℤ)=j
    · simpa [build,bucket,eq] using ih
    · have h : compare (v%(r:ℤ)) j ≠ .eq := by simpa using eq
      simpa [build,bucket,Std.TreeMap.getElem?_insert,h,eq] using ih

def lookup (index : ExactIndex) (t : Bins) (r cap k : ℕ) (v : ℤ) : Option Mask := do
  let a := bucket t (v%(r:ℤ))
  if a.size > cap then none else
    let key ← a[k]?
    index.entries[key]?

def others (idx : ExactIndex) (v : ℤ) := idx.entries.keys.toFinset.erase v

theorem count (idx : ExactIndex) (r : ℕ) (v : ℤ) (hv : v∈idx.entries.keys) :
    let t := build r idx.entries.keys
    (bucket t (v%(r:ℤ))).size = (competitors v (others idx v) r).card+1 := by
  classical
  let xs := idx.entries.keys
  let pred := fun u : ℤ => u%(r:ℤ)=v%(r:ℤ)
  let F := xs.toFinset.filter pred
  have mem : v∈F := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,rfl⟩
  have he : competitors v (others idx v) r=F.erase v := Finset.filter_erase ..
  have hlen : (xs.filter (fun u => decide (pred u))).length=F.card := by
    have id : (xs.filter (fun u => decide (pred u))).toFinset=F := by ext u; simp [F]
    rw [← id,List.toFinset_card_of_nodup (idx.entries.nodup_keys.filter _)]
  have arr := congrArg List.length (bucket_spec r xs (v%(r:ℤ)))
  simp only [Array.length_toList,List.length_reverse] at arr
  have hpos := Finset.card_pos.mpr ⟨v,mem⟩
  change _ = _+1
  rw [he,Finset.card_erase_of_mem mem]
  exact (arr.trans hlen).trans (by omega)

/-- A bound on the actual secondary-prime competitor count supplies a
bounded array rank returning the precise mask stored by the primary tree. -/
theorem hit (idx : ExactIndex) (r T : ℕ) (v goal : ℤ) (u : Mask)
    (get : idx.entries[v]?=some u) (hg : goal%(r:ℤ)=v%(r:ℤ))
    (few : (competitors v (others idx v) r).card < T) :
    ∃ k<T, lookup idx (build r idx.entries.keys) r T k goal=some u := by
  let t := build r idx.entries.keys
  let a := bucket t (v%(r:ℤ))
  have hv : v ∈ idx.entries.keys := Std.TreeMap.mem_keys.mpr ((Std.TreeMap.getElem?_eq_some_iff.mp get).1)
  have size : a.size≤T := by have H := count idx r v hv; change a.size=_ at H; omega
  have member : v∈a.toList := by rw [show a.toList=_ from bucket_spec r _ _]; simp [hv]
  obtain ⟨i,hi,hval⟩ := List.getElem_of_mem member
  have hget : a[i]?=some v := by
    have hl : i<a.size := by simpa using hi
    rw [getElem?_pos a i hl]
    exact congrArg some hval
  refine ⟨i,lt_of_lt_of_le (by simpa using hi) size,?_⟩
  unfold lookup
  rw [hg]
  change (if a.size>T then none else a[i]?.bind (fun key => idx.entries[key]?))=some u
  simp [Nat.not_lt.mpr size,hget,get]

/-- Apply the secondary prime retention theorem to the actual stored values
and the actual bounded array decoder for one fixed original pivot. -/
theorem retained (idx : ExactIndex) (v : ℤ) (u : Mask) (get : idx.entries[v]?=some u)
    (P : Finset ℕ) (prime : ∀ r ∈ P,r.Prime) (nonempty : P.Nonempty)
    (D T : ℕ) (ht : 0<T) (bits : ∀ z ∈ others idx v,(v-z).natAbs<2^D)
    (budget : 1000*(others idx v).card*D ≤ T*P.card) :
    (999:ℝ)/1000 ≤ ((P.filter (fun r => ∃ k : Fin T, lookup idx (build r idx.entries.keys) r T k v=some u)).card:ℝ)/P.card := by
  have keep := retention v (others idx v) (by simp [others]) P nonempty prime D T ht bits budget
  apply keep.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (by
    intro r hr
    obtain ⟨inside,ok⟩ := Finset.mem_filter.mp hr
    obtain ⟨k,hk,hget⟩ := hit idx r T v v u get rfl ok
    exact Finset.mem_filter.mpr ⟨inside,⟨⟨k,hk⟩,hget⟩⟩)
end PESS.ResidueBuckets
