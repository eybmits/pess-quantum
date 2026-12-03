import Historical.IntegerHeadlineBuckets
import PESS.SortCost

/-! Charged primary pivot index. Store original input positions in a sparse
ordinary radix trie and retrieve the corresponding masks from one flat array.
Right-to-left insertion gives the exact representative of the original tree. -/
namespace PESS.IntegerHeadlinePrimary

open IntegerHeadlineBuckets PivotAccess PaperBirthday PESSProof.Integer

/-- One unit per visited pair of input cells, including the final test. -/
def sumKey : List ℕ → Mask → ℕ × ℕ
  | w::ws, b::bs =>
    let tail := sumKey ws bs
    ((if b then w else 0) + tail.1, tail.2+1)
  | _, _ => (0,1)

theorem sumKey_value (ws : List ℕ) (x : Mask) : (sumKey ws x).1 = selectedSum ws x := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => cases x with
    | nil => rfl
    | cons b bs => simp only [sumKey,selectedSum,ih]

theorem sumKey_work (ws : List ℕ) (x : Mask) : (sumKey ws x).2 ≤ ws.length+1 := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => cases x with
    | nil => simp [sumKey]
    | cons b bs => simpa [sumKey] using ih bs

def install (ws : List ℕ) (depth : ℕ) : ℕ → List Mask → Trie × ℕ
  | _, [] => (.empty,0)
  | off, x::xs =>
    let tail := install ws depth (off+1) xs
    let key := sumKey ws x
    let out := insert depth key.1 (off:ℤ) tail.1
    (out.1,tail.2+key.2+out.2+1)

theorem install_work (ws : List ℕ) (depth off : ℕ) (xs : List Mask) :
    (install ws depth off xs).2 ≤ (ws.length+depth+3)*xs.length := by
  induction xs generalizing off with
  | nil => simp [install]
  | cons x xs ih =>
    have h := ih (off+1)
    have hkey := sumKey_work ws x
    simp only [install,insert_work,List.length_cons,Nat.mul_succ]
    omega

/-- A query checks the signed range before inspecting the trie. The last
three operations allow the head, integer-to-index conversion, and array read. -/
def get (limit depth : ℕ) (t : Trie) (data : Array Mask) (v : ℤ) : Option Mask × ℕ :=
  if 0 ≤ v ∧ v ≤ (limit:ℤ) then
    let node := follow depth v.toNat t
    (node.1.2.head?.bind (fun i => data[i.toNat]?), node.2+4)
  else (none,1)

theorem get_work (limit depth : ℕ) (t : Trie) (data : Array Mask) (v : ℤ) :
    (get limit depth t data v).2 ≤ depth+5 := by
  simp only [get]
  split <;> simp [follow_work]

private theorem get_insert (limit : ℕ) (k : ℕ) (hk : k≤limit) (off : ℕ)
    (t : Trie) (data : Array Mask) (v : ℤ) :
    (get limit limit.size (insert limit.size k (off:ℤ) t).1 data v).1 =
      if (k:ℤ) = v then data[off]? else (get limit limit.size t data v).1 := by
  simp only [get]
  by_cases hv : 0≤v ∧ v≤(limit:ℤ)
  · rw [ite_eq_left hv, ite_eq_left hv]
    have kbound := hk.trans_lt (Nat.lt_size_self limit)
    have jbound : v.toNat < 2 ^ limit.size := lt_of_le_of_lt (by omega) (Nat.lt_size_self limit)
    rw [follow_insert _ _ _ kbound jbound]
    by_cases eq : (k:ℤ)=v
    · rw [ite_eq_left eq, ite_eq_left (show k=v.toNat by omega)]
      simp [add]
    · simp [eq,show k≠v.toNat by omega]
  · simp [hv,show (k:ℤ)≠v by omega]

private theorem get_empty (n : ℕ) (a : Array Mask) (v : ℤ) :
    (get n n.size .empty a v).1 = none := by
  simp only [get,follow_empty]
  split <;> rfl

theorem get_install (ws : List ℕ) (xs : List Mask) (off : ℕ) (data : Array Mask)
    (loc : ∀ i < xs.length, data[off+i]? = xs[i]?) (v : ℤ) :
    (get ws.sum ws.sum.size (install ws ws.sum.size off xs).1 data v).1 =
      (representativeTable (pivotKey ws) xs)[v]? := by
  induction xs generalizing off with
  | nil => simp [install,get_empty,representativeTable]
  | cons x xs ih =>
    have hd : data[off]? = some x := by simpa using loc 0 (by simp)
    have next : ∀ i < xs.length, data[off+1+i]? = xs[i]? := by
      intro i hi
      simpa [show off+1+i = off+(i+1) by omega] using loc (i+1) (by simp [hi])
    simp only [install,sumKey_value,representativeTable,Std.TreeMap.getElem?_insert]
    rw [get_insert _ _ (selectedSum_le ws x), ih _ next]
    by_cases eq : pivotKey ws x=v
    · have he : (selectedSum ws x:ℤ) = v := eq
      simp [eq,he,hd]
    · have hc : compare (pivotKey ws x) v ≠ .eq := by simpa using eq
      rw [ite_eq_right (show (selectedSum ws x:ℤ) ≠ v from eq),ite_eq_right hc]

structure Prepared where
  limit : ℕ
  depth : ℕ
  t : Trie
  data : Array Mask

def prepare (ws : List ℕ) (xs : List Mask) : Prepared × ℕ :=
  let lim := ws.sum
  let depth := lim.size
  let t := install ws depth 0 xs
  (⟨lim,depth,t.1,xs.toArray⟩,t.2+xs.length+ws.length+depth+1)

def lookup (p : Prepared) (v : ℤ) := get p.limit p.depth p.t p.data v

theorem lookup_eq (ws : List ℕ) (xs : List Mask) (v : ℤ) :
    (lookup (prepare ws xs).1 v).1 = (index ws xs).entries[v]? := by
  exact get_install ws xs 0 xs.toArray (by simp) v

theorem lookup_work (ws : List ℕ) (xs : List Mask) (v : ℤ) :
    (lookup (prepare ws xs).1 v).2 ≤ ws.sum.size+5 :=
  get_work .. 

theorem prepare_work (ws : List ℕ) (xs : List Mask) :
    (prepare ws xs).2 ≤ (ws.length+ws.sum.size+4)*xs.length+ws.length+ws.sum.size+1 := by
  have h := install_work ws ws.sum.size 0 xs
  simp only [prepare]
  nlinarith

/-- Stop the comparison at its first unequal bit. -/
def equalBits : Mask → Mask → Bool × ℕ
  | [], [] => (true,1)
  | x::xs, y::ys => if x=y then
      let out := equalBits xs ys
      (out.1,out.2+1)
    else (false,1)
  | _, _ => (false,1)

theorem equalBits_value (x y : Mask) : (equalBits x y).1 = decide (x=y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [equalBits]
  | cons a x ih =>
    cases y with
    | nil => simp [equalBits]
    | cons b y => by_cases eq : a=b <;> simp [equalBits,eq,ih]

theorem equalBits_work (x y : Mask) : (equalBits x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [equalBits]
  | cons a x ih =>
    cases y with
    | nil => simp [equalBits]
    | cons b y =>
      by_cases eq : a=b
      · simpa [equalBits,eq] using ih y
      · simp [equalBits,eq]

def candidate (ws : List ℕ) (p : Prepared) (x : Mask) : Option MaskPair × ℕ :=
  let key := sumKey ws x
  let hit := lookup p (key.1:ℤ)
  match hit.1 with
  | none => (none,key.2+hit.2+1)
  | some y =>
    let eq := equalBits x y
    (if eq.1 then none else some (x,y),key.2+hit.2+eq.2+1)

theorem candidate_value (ws : List ℕ) (xs : List Mask) (x : Mask) :
    (candidate ws (prepare ws xs).1 x).1 =
      ((index ws xs).entries[pivotKey ws x]?).bind
        (fun y => if x=y then none else some (x,y)) := by
  simp only [candidate,sumKey_value, ← show pivotKey ws x=(selectedSum ws x:ℤ) from rfl,lookup_eq]
  cases ((index ws xs).entries[pivotKey ws x]?) <;> simp [equalBits_value]

theorem candidate_work (ws : List ℕ) (xs : List Mask) (x : Mask) :
    (candidate ws (prepare ws xs).1 x).2 ≤ ws.length+ws.sum.size+x.length+8 := by
  have a := sumKey_work ws x
  have b := lookup_work ws xs ((sumKey ws x).1:ℤ)
  simp only [candidate]
  split
  · dsimp only; omega
  · rename_i y h
    have d := equalBits_work x y
    dsimp only; omega

def firstPair (ws : List ℕ) (p : Prepared) : List Mask → Option MaskPair × ℕ
  | [] => (none,1)
  | x::xs =>
    let out := candidate ws p x
    match out.1 with
    | some xy => (some xy,out.2+1)
    | none =>
      let tail := firstPair ws p xs
      (tail.1,out.2+1+tail.2)

private theorem firstPair_value (ws : List ℕ) (xs todo : List Mask) :
    (firstPair ws (prepare ws xs).1 todo).1 =
      todo.findSome? (fun x => ((index ws xs).entries[pivotKey ws x]?).bind
        (fun y => if x=y then none else some (x,y))) := by
  induction todo with
  | nil => rfl
  | cons x todo ih =>
    simp only [firstPair, List.findSome?_cons, candidate_value]
    cases ((index ws xs).entries[pivotKey ws x]?).bind (fun y => if x=y then none else some (x,y)) <;> simp [ih]

theorem early_eq (ws : List ℕ) (xs : List Mask) :
    (firstPair ws (prepare ws xs).1 xs).1 = (index ws xs).early :=
  firstPair_value ws xs xs

theorem firstPair_work (ws : List ℕ) (xs todo : List Mask) (M : ℕ)
    (hh : ∀ x∈todo, x.length≤M) :
    (firstPair ws (prepare ws xs).1 todo).2 ≤ (ws.length+ws.sum.size+M+9)*todo.length+1 := by
  induction todo with
  | nil => simp [firstPair]
  | cons x todo ih =>
    have hx := hh x (by simp)
    have ht := ih (fun y hy => hh y (by simp [hy]))
    have h := candidate_work ws xs x
    simp only [firstPair, List.length_cons, Nat.mul_succ]
    split <;> dsimp only <;> omega

/-- Drop adjacent equal keys after sorting. Each input cell is visited once. -/
def unique : List ℤ → List ℤ × ℕ
  | [] => ([],0)
  | [x] => ([x],1)
  | x::y::xs =>
    let tail := unique (y::xs)
    (if x=y then tail.1 else x::tail.1,tail.2+1)

theorem unique_work (xs : List ℤ) : (unique xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => rfl
    | cons y ys => simpa only [unique, List.length_cons] using congrArg (·+1) ih

theorem unique_mem (xs : List ℤ) (v : ℤ) : v∈(unique xs).1 ↔ v∈xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases eq : x=y
      · subst x; simpa [unique,List.mem_cons,or_assoc] using ih
      · simp [unique,eq,ih]

theorem unique_sorted (xs : List ℤ) (hs : xs.Pairwise (· ≤ ·)) :
    (unique xs).1.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => cases xs with
    | nil => simp [unique]
    | cons y ys =>
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
      by_cases eq : x=y
      · simpa [unique,eq] using ih ht
      · simp only [unique,ite_eq_right eq,List.pairwise_cons]
        refine ⟨?_, ih ht⟩
        intro z hz
        have hxy : x<y := lt_of_le_of_ne (hx y (by simp)) eq
        rcases List.mem_cons.mp ((unique_mem _ z).mp hz) with rfl|hm
        · exact hxy
        · exact hxy.trans_le ((List.pairwise_cons.mp ht).1 z hm)

def collect (ws : List ℕ) : List Mask → List ℤ × ℕ
  | [] => ([],0)
  | x::xs =>
    let k := sumKey ws x
    let tail := collect ws xs
    ((k.1:ℤ)::tail.1,k.2+tail.2+1)

theorem collect_value (ws : List ℕ) (xs : List Mask) :
    (collect ws xs).1 = xs.map (pivotKey ws) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect,sumKey_value,ih,pivotKey]

theorem collect_work (ws : List ℕ) (xs : List Mask) :
    (collect ws xs).2 ≤ (ws.length+2)*xs.length := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have h := sumKey_work ws x
    simp only [collect,List.length_cons,Nat.mul_succ]
    omega

/-- Exact sorted distinct-key list consumed by the secondary constructor. -/
def keys (ws : List ℕ) (xs : List Mask) : List ℤ × ℕ :=
  let raw := collect ws xs
  let sorted := SortCost.sortWithCost (fun x y => decide (x≤y)) raw.1
  let out := unique sorted.1
  (out.1,raw.2+sorted.2+out.2)

private theorem keys_mem (ws : List ℕ) (xs : List Mask) (v : ℤ) :
    v∈(representativeTable (pivotKey ws) xs).keys ↔ v∈xs.map (pivotKey ws) := by
  induction xs with
  | nil => simp [representativeTable]
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,Std.TreeMap.mem_keys] at ih ⊢
    rw [representativeTable,Std.TreeMap.mem_insert,ih]
    rw [Int.compare_eq_eq, (eq_comm : pivotKey ws x = v ↔ v = pivotKey ws x)]

theorem keys_eq (ws : List ℕ) (xs : List Mask) : (keys ws xs).1 = (index ws xs).entries.keys := by
  let raw := xs.map (pivotKey ws)
  change (unique (SortCost.sortWithCost _ (collect ws xs).1).1).1 =
    (representativeTable (pivotKey ws) xs).keys
  rw [collect_value,SortCost.sort_output]
  change (unique (SortedDictionary.sorted id raw)).1 = _
  apply List.Pairwise.eq_of_mem_iff (unique_sorted _ (SortedDictionary.sorted_keys id raw))
  · simpa only [Int.compare_eq_lt] using (Std.TreeMap.ordered_keys (t:=representativeTable (pivotKey ws) xs))
  · intro v
    exact (unique_mem _ v).trans ((SortedDictionary.sorted_perm id raw).mem_iff.trans (keys_mem ws xs v).symm)

theorem keys_work (ws : List ℕ) (xs : List Mask) :
    (keys ws xs).2 ≤ (ws.length + 5*(xs.length.log2+1)+3)*xs.length := by
  have a := collect_work ws xs
  have b := SortCost.sort_work_bound (fun (x y : ℤ) => decide (x≤y)) (collect ws xs).1
  have l : (collect ws xs).1.length = xs.length := by simp [collect_value]
  rw [l] at b
  simp only [keys,unique_work,SortCost.sort_length,l]
  nlinarith

/-- Use both prepared tries at one measured address. -/
def lookupBoth (p : Prepared) (t : Trie) (r cap k : ℕ) (v : ℤ) : Option Mask × ℕ :=
  let b := lookupKey r cap k v t
  match b.1 with
  | none => (none,b.2+1)
  | some key =>
    let out := lookup p key
    (out.1,b.2+out.2+1)

theorem lookupBoth_eq (ws : List ℕ) (xs : List Mask) (r cap k : ℕ) (v : ℤ) (hr : 0<r) :
    (lookupBoth (prepare ws xs).1 (compile r (keys ws xs).1 .empty).1 r cap k v).1 =
      ResidueBuckets.lookup (index ws xs) (ResidueBuckets.build r (index ws xs).entries.keys)
        r cap k v := by
  rw [← IntegerHeadlineBuckets.lookup_eq _ _ hr]
  simp only [lookupBoth,keys_eq,lookup_eq]
  cases (lookupKey r cap k v (compile r (index ws xs).entries.keys .empty).1).1 <;> rfl

theorem lookupBoth_work (p : Prepared) (t : Trie) (r cap k : ℕ) (v : ℤ) :
    (lookupBoth p t r cap k v).2 ≤ r.size+cap+p.depth+8 := by
  have a := IntegerHeadlineBuckets.lookup_work r cap k v t
  simp only [lookupBoth]
  split
  · dsimp only; omega
  · rename_i key h
    have b := get_work p.limit p.depth p.t p.data key
    dsimp only [lookup] at *
    omega

end PESS.IntegerHeadlinePrimary
