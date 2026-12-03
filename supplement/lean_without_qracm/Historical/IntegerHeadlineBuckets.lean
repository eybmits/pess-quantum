import Historical.ResidueFamily

/-! A classical radix trie for the secondary-prime dictionary. Its leaves hold a
cached count and a persistent list. Each insertion conses its key once. Following
the measured address uses one ordinary pointer at each level. The counts below
are visited trie nodes and list cells, with an additional unit per input key or
query for its residue. Arithmetic on word-sized indices has polynomial bit cost. -/
namespace PESS.IntegerHeadlineBuckets

abbrev Cell := ℕ × List ℤ

inductive Trie where
  | empty
  | leaf (cell : Cell)
  | branch (left right : Trie)

def child (t : Trie) (even : Bool) : Trie :=
  match t with
  | .branch l r => if even then l else r
  | _ => .empty

def replaceChild (t : Trie) (even : Bool) (u : Trie) : Trie :=
  if even then .branch u (child t false) else .branch (child t true) u

private theorem child_replace (t u : Trie) (a b : Bool) :
    child (replaceChild t a u) b = if a = b then u else child t b := by
  cases a <;> cases b <;> rfl

def contents : Trie → Cell
  | .leaf c => c
  | _ => (0, [])

def add (x : ℤ) (c : Cell) : Cell := (c.1 + 1, x :: c.2)

def follow : ℕ → ℕ → Trie → Cell × ℕ
  | 0, _, t => (contents t, 1)
  | h+1, k, t =>
    let out := follow h (k/2) (child t (k%2 = 0))
    (out.1, out.2 + 1)

def insert : ℕ → ℕ → ℤ → Trie → Trie × ℕ
  | 0, _, x, t => (.leaf (add x (contents t)), 1)
  | h+1, k, x, t =>
    let even := decide (k%2 = 0)
    let out := insert h (k/2) x (child t even)
    (replaceChild t even out.1, out.2 + 1)

theorem follow_work (h k : ℕ) (t : Trie) : (follow h k t).2 = h+1 := by
  induction h generalizing k t with
  | zero => rfl
  | succ h ih => simp [follow, ih]

theorem insert_work (h k : ℕ) (x : ℤ) (t : Trie) : (insert h k x t).2 = h+1 := by
  induction h generalizing k t with
  | zero => rfl
  | succ h ih => simp [insert, ih]

theorem follow_insert (h i j : ℕ) (hi : i<2^h) (hj : j<2^h) (x : ℤ) (t : Trie) :
    (follow h j (insert h i x t).1).1 =
      if i=j then add x (follow h j t).1 else (follow h j t).1 := by
  induction h generalizing i j t with
  | zero =>
    have : i = j := by simp at hi hj; omega
    simp [follow,insert,contents,this]
  | succ h ih =>
    rw [pow_succ] at hi hj
    simp only [follow, insert, child_replace]
    by_cases eq : i % 2 = j % 2
    · have hb : decide (i%2=0) = decide (j%2=0) := by rw [eq]
      rw [ite_eq_left hb, ih _ _ (by omega) (by omega)]
      simp [show (i/2=j/2) ↔ i=j by omega,hb]
    · have hb : decide (i%2=0) ≠ decide (j%2=0) := by
        intro same
        by_cases ei : i%2=0 <;> by_cases ej : j%2=0 <;> simp_all
      rw [ite_eq_right hb, ite_eq_right (show i ≠ j by omega)]

theorem follow_empty (h j : ℕ) : (follow h j .empty).1 = (0,[]) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => exact ih _

def address (r : ℕ) (v : ℤ) := (v % (r:ℤ)).toNat

private theorem address_lt (r : ℕ) (hr : 0<r) (v : ℤ) : address r v < 2^r.size := by
  apply lt_trans _ (Nat.lt_size_self r)
  have low := Int.emod_nonneg v (show (r:ℤ) ≠ 0 by omega)
  have high := Int.emod_lt_of_pos v (show (0:ℤ) < r by omega)
  unfold address
  omega

private theorem address_eq (r : ℕ) (hr : 0<r) (u v : ℤ) :
    address r u = address r v ↔ u%(r:ℤ) = v%(r:ℤ) := by
  have hu := Int.emod_nonneg u (show (r:ℤ) ≠ 0 by omega)
  have hv := Int.emod_nonneg v (show (r:ℤ) ≠ 0 by omega)
  unfold address
  omega

def compile (r : ℕ) : List ℤ → Trie → Trie × ℕ
  | [], t => (t,0)
  | x::xs, t =>
    let step := insert r.size (address r x) x t
    let rest := compile r xs step.1
    (rest.1,step.2 + 1 + rest.2)

theorem compile_work (r : ℕ) (xs : List ℤ) (t : Trie) :
    (compile r xs t).2 = (r.size+2)*xs.length := by
  induction xs generalizing t with
  | nil => simp [compile]
  | cons x xs ih => simp [compile,insert_work,ih,Nat.mul_succ]; omega

theorem compile_contents (r : ℕ) (hr : 0<r) (v : ℤ) (xs : List ℤ) (t : Trie) :
    let sel := xs.filter (fun u => u%(r:ℤ) = v%(r:ℤ))
    let old := (follow r.size (address r v) t).1
    (follow r.size (address r v) (compile r xs t).1).1 =
      (sel.length+old.1,sel.reverse ++ old.2) := by
  induction xs generalizing t with
  | nil => simp [compile]
  | cons x xs ih =>
    simp only [compile]
    rw [ih,follow_insert _ _ _ (address_lt r hr x) (address_lt r hr v)]
    simp only [address_eq r hr]
    by_cases he : x%(r:ℤ) = v%(r:ℤ)
    · simp [he,add,List.reverse_cons,List.append_assoc]; omega
    · simp [he]

/-- Exact old order, including on repeated equal input keys. -/
theorem prepared_contents (r : ℕ) (hr : 0<r) (v : ℤ) (xs : List ℤ) :
    (follow r.size (address r v) (compile r xs .empty).1).1 =
      ((ResidueBuckets.bucket (ResidueBuckets.build r xs) (v%(r:ℤ))).size,
       (ResidueBuckets.bucket (ResidueBuckets.build r xs) (v%(r:ℤ))).toList) := by
  have h := ResidueBuckets.bucket_spec r xs (v%(r:ℤ))
  have hsize := congrArg List.length h
  simp only [Array.length_toList,List.length_reverse] at hsize
  rw [compile_contents r hr, follow_empty, h, hsize]
  simp

def readRank : ℕ → List ℤ → Option ℤ × ℕ
  | _, [] => (none,1)
  | 0, x::_ => (some x,1)
  | j+1, _::xs =>
    let out := readRank j xs
    (out.1,out.2+1)

theorem readRank_value (k : ℕ) (xs : List ℤ) : (readRank k xs).1 = xs[k]? := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with
    | nil => rfl
    | cons x xs => exact ih _

theorem readRank_work (k : ℕ) (xs : List ℤ) : (readRank k xs).2 ≤ k+1 := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [readRank]
  | succ k ih => cases xs with
    | nil => simp [readRank]
    | cons x xs => simpa [readRank] using ih xs

def lookupKey (r cap k : ℕ) (v : ℤ) (t : Trie) : Option ℤ × ℕ :=
  let bin := follow r.size (address r v) t
  if bin.1.1 ≤ cap ∧ k < cap then
    let out := readRank k bin.1.2
    (out.1, bin.2 + out.2 + 1)
  else (none, bin.2+1)

theorem lookup_work (r cap k : ℕ) (v : ℤ) (t : Trie) :
    (lookupKey r cap k v t).2 ≤ r.size + cap + 2 := by
  simp only [lookupKey]
  split_ifs with hk
  · have h := readRank_work k (follow r.size (address r v) t).1.2
    simp only [follow_work]; omega
  · simp [follow_work]

/-- Replacing the secondary bucket stage preserves each individual decoder result.
The final primary index lookup is the existing ordinary pivot dictionary. -/
theorem lookup_eq (idx : PivotAccess.ExactIndex) (r : ℕ) (hr : 0<r)
    (cap k : ℕ) (v : ℤ) :
    ((lookupKey r cap k v (compile r idx.entries.keys .empty).1).1.bind
      (fun key => idx.entries[key]?)) =
    ResidueBuckets.lookup idx (ResidueBuckets.build r idx.entries.keys) r cap k v := by
  simp only [lookupKey, ResidueBuckets.lookup]
  rw [prepared_contents r hr]
  set a := ResidueBuckets.bucket (ResidueBuckets.build r idx.entries.keys) (v%(r:ℤ))
  by_cases hc : a.size ≤ cap
  · rw [ite_eq_right (by omega : ¬a.size>cap)]
    by_cases hk : k<cap
    · rw [ite_eq_left ⟨hc,hk⟩,readRank_value]
      simp
    · rw [ite_eq_right (by simp [hk])]
      simp [getElem?_neg (c:=a) (i:=k) (by omega)]
  · rw [ite_eq_left (by omega : a.size>cap), ite_eq_right (by simp [hc])]
    rfl

open PivotAccess CorrectionAccess DictionaryWords ResidueFamily

def read {m : ℕ} [NeZero m] (ws os : List ℕ) (idx : ExactIndex) (t : Trie)
    (b : CountingEncoding.PreparedBin m) (cap rank r T k Q : ℕ) (v : ℤ) : Option MaskPair :=
  (if b.size ≤ cap ∧ rank < b.size then do
    let digits ← CountingEncoding.decodePrepared b rank
    let z := unpack ws.length digits
    let u ← (lookupKey r T k (v-cost ws os z) t).1.bind (fun key => idx.entries[key]?)
    let x ← restore u z.1
    return (x,z.2)
  else none).bind (ResidueQuery.validate ws os Q v)

theorem read_eq {m : ℕ} [NeZero m] (ws os : List ℕ) (idx : ExactIndex)
    (b : CountingEncoding.PreparedBin m) (cap rank r T k Q : ℕ) (v : ℤ) (hr : 0<r) :
    read ws os idx (compile r idx.entries.keys .empty).1 b cap rank r T k Q v =
      ResidueQuery.read ws os idx (ResidueBuckets.build r idx.entries.keys) b cap rank r T k Q v := by
  simp only [read, ResidueQuery.read, lookup_eq idx r hr]

/-- Construct each ordinary table once, before receiving its query address. -/
def decode {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) :
    Fin C.cap → Fin C.addressSize → Option MaskPair :=
  letI := C.modulusNe z.1
  let F := C.firstTable z.1
  let rows := F.slots.map fun row => (row.1,row.2,(compile z.2.val row.2.entries.keys .empty).1)
  fun target a =>
    let pos := C.coordinates.symm a
    rows[pos.1.1.val]?.bind fun row =>
      read ws os row.2.1 row.2.2 (F.correction ((target.val:ℤ)-row.1.val))
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (z.1.1.val*z.2.val) target.val

/-- Pointwise preservation for the full prepared decoder and every random tape. -/
theorem decode_eq {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) :
    decode C z = C.decode z := by
  funext v a
  let _ := C.modulusNe z.1
  simp only [decode, Parameters.decode, Parameters.prepare, Array.getElem?_map]
  cases ((C.firstTable z.1).slots[(C.coordinates.symm a).1.1.val]?) with
  | none => rfl
  | some row => exact read_eq ws os row.2 _ _ _ _ _ _ _ _ (C.primeR _ z.2.property).pos

end PESS.IntegerHeadlineBuckets
