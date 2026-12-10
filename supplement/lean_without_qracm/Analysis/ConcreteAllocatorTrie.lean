import Analysis.ConcreteAllocator
import Historical.IntegerRunResources

/-! A static radix trie backed by ordinary words. A branch stores only the
size of its left interval. The enclosing interval determines the right
child's boundary, and empty subtrees consume no cells. -/
namespace PESS.ConcreteAllocatorTrie
open IntegerWordArena ConcreteAllocator IntegerHeadlineBuckets IntegerRunResources

private def signedWord (z : ℤ) : ℕ := if 0 ≤ z then 2*z.natAbs else 2*z.natAbs-1
private def signedValue (u : ℕ) : ℤ := if u%2=0 then (u/2 : ℕ) else -((u/2+1 : ℕ) : ℤ)

private theorem signed_roundtrip (z : ℤ) : signedValue (signedWord z) = z := by
  cases z with
  | ofNat z => simp [signedValue,signedWord]
  | negSucc z =>
    simp only [signedWord, Int.natAbs_negSucc, Int.negSucc_not_nonneg, ite_false, signedValue]
    have odd : (2*(z+1)-1)%2 ≠ 0 := by omega
    rw [ite_eq_right odd]
    omega

/-- The head word distinguishes a branch from a leaf. A branch stores a
relative subtree size, while a leaf stores its count and signed payload. -/
def pack : Trie → List ℕ
  | .empty => []
  | .leaf (count,keys) => (2*count+1) :: keys.map signedWord
  | .branch l r => (2*trieWords l) :: (pack l ++ pack r)

theorem pack_words (t : Trie) : (pack t).length = trieWords t := by
  induction t with
  | empty => rfl
  | leaf c => rcases c with ⟨count,keys⟩; simp [pack,trieWords,Nat.add_comm]
  | branch l r il ir => simp [pack,trieWords,il,ir]; omega

/-- Cached subtree widths for a sequential emission pass. -/
inductive Layout where
  | empty
  | leaf (count : ℕ) (keys : List ℤ)
  | branch (leftWords : ℕ) (left right : Layout)

/-- Inspect every trie node once and every leaf list once to obtain the
subtree lengths. The result shares the original immutable key lists. -/
def layout : Trie → Layout × ℕ × ℕ
  | .empty => (.empty,0,1)
  | .leaf (count,keys) => (.leaf count keys,1+keys.length,keys.length+2)
  | .branch l r =>
    let left := layout l
    let right := layout r
    (.branch left.2.1 left.1 right.1,1+left.2.1+right.2.1,left.2.2+right.2.2+3)

/-- Emit in preorder. The accumulator prevents subtree data from being
copied at each enclosing branch. -/
def emit : Layout → List ℕ → List ℕ × ℕ
  | .empty, tail => (tail,1)
  | .leaf count xs, tail => ((2*count+1)::xs.foldr (fun z out => signedWord z::out) tail,3*xs.length+3)
  | .branch leftWords left right, tail =>
    let outRight := emit right tail
    let outLeft := emit left outRight.1
    ((2*leftWords)::outLeft.1,outRight.2+outLeft.2+3)

private theorem emit_keys (xs : List ℤ) (tail : List ℕ) :
    xs.foldr (fun z out => signedWord z::out) tail = xs.map signedWord++tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem layout_words (t : Trie) : (layout t).2.1 = trieWords t := by
  induction t with
  | empty => rfl
  | leaf c => rcases c with ⟨count,xs⟩; rfl
  | branch l r il ir => simp [layout,trieWords,il,ir]

theorem emit_value (t : Trie) (tail : List ℕ) : (emit (layout t).1 tail).1 = pack t++tail := by
  induction t generalizing tail with
  | empty => rfl
  | leaf c => rcases c with ⟨count,xs⟩; simp [layout,emit,pack]
  | branch l r il ir => simp [layout,emit,pack,layout_words,il,ir,List.append_assoc]

/-- Both passes use a constant number of operations per retained word.
The linear term also covers empty child constructors. -/
theorem layout_work (t : Trie) (tail : List ℕ) :
    (layout t).2.2+(emit (layout t).1 tail).2 ≤ 8*trieWords t+2 := by
  induction t generalizing tail with
  | empty => simp [layout,emit,trieWords]
  | leaf c => rcases c with ⟨count,xs⟩; simp [layout,emit,trieWords]; omega
  | branch l r il ir =>
    have left := il (emit (layout r).1 tail).1
    have right := ir tail
    simp only [layout,emit,trieWords]
    omega

private def KeysFit (B : ℕ) : Trie → Prop
  | .empty => True
  | .leaf (count,keys) => count=keys.length ∧ ∀ x∈keys, x.natAbs ≤ B
  | .branch l r => KeysFit B l ∧ KeysFit B r

private theorem metadata_word (n v : ℕ) (fits : v ≤ capacity n) :
    2*v+1 < 2^wordBits n := by
  have t := fits.trans_lt (Nat.lt_size_self (capacity n))
  have two : 2*v+1 < 2^((capacity n).size+1) := by rw [pow_succ]; omega
  apply two.trans_le (Nat.pow_le_pow_right (by decide) _)
  unfold wordBits
  omega

private theorem pack_width {n B : ℕ} (t : Trie) (span : trieWords t ≤ capacity n)
    (good : KeysFit B t) (keyWord : 2*B < 2^wordBits n) : ∀ u ∈ pack t, u < 2^wordBits n := by
  induction t with
  | empty => simp [pack]
  | leaf c =>
    rcases c with ⟨count,xs⟩
    simp only [KeysFit] at good
    intro u hu
    rw [pack,List.mem_cons,List.mem_map] at hu
    rcases hu with step | ⟨x,hx,rfl⟩
    · rw [step]
      apply metadata_word n count
      simp only [trieWords] at span
      omega
    · have h := good.2 x hx
      unfold signedWord
      split <;> omega
  | branch l r il ir =>
    simp only [KeysFit] at good
    simp only [trieWords] at span
    intro u hu
    rw [pack,List.mem_cons,List.mem_append] at hu
    rcases hu with h | h | h
    · rw [h]; exact (Nat.le_succ _).trans_lt (metadata_word n (trieWords l) (by omega))
    · exact il (by omega) good.1 u h
    · exact ir (by omega) good.2 u h

private theorem insert_fit {B : ℕ} (d k : ℕ) (x : ℤ) (hx : x.natAbs ≤ B) (t : Trie)
    (good : KeysFit B t) : KeysFit B (IntegerHeadlineBuckets.insert d k x t).1 := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty => simp [IntegerHeadlineBuckets.insert,KeysFit,add,contents,hx]
    | leaf c =>
      rcases c with ⟨count,xs⟩
      simp only [KeysFit] at good
      simpa [IntegerHeadlineBuckets.insert,KeysFit,add,contents,hx,good.1] using good.2
    | branch l r => simp [IntegerHeadlineBuckets.insert,KeysFit,add,contents,hx]
  | succ d ih =>
    cases t <;> by_cases even : k%2=0 <;>
      simp [IntegerHeadlineBuckets.insert,KeysFit,even,replaceChild,child] at good ⊢ <;>
      first
      | exact ih _ _ (by trivial)
      | exact ⟨ih _ _ good.1,good.2⟩
      | exact ⟨good.1,ih _ _ good.2⟩

private theorem compile_fit {B : ℕ} (r : ℕ) (xs : List ℤ) (t : Trie)
    (keysFit : ∀ x∈xs,x.natAbs ≤ B) (tFit : KeysFit B t) : KeysFit B (compile r xs t).1 := by
  induction xs generalizing t with
  | nil => exact tFit
  | cons x xs ih =>
    simpa only [compile] using ih (IntegerHeadlineBuckets.insert r.size (address r x) x t).1
      (fun z hz => keysFit z (List.mem_cons_of_mem _ hz))
      (insert_fit r.size (address r x) x (keysFit x (List.mem_cons_self ..)) t tFit)

/-- Actual compiled residue-trie words fit once the admitted signed keys
and the allocated frame have their existing scalar bounds. -/
theorem compile_width {n B : ℕ} (r : ℕ) (xs : List ℤ)
    (span : trieWords (compile r xs .empty).1 ≤ capacity n)
    (keysFit : ∀ x∈xs,x.natAbs ≤ B) (keyWord : 2*B < 2^wordBits n) :
    ∀ u ∈ pack (compile r xs .empty).1, u < 2^wordBits n :=
  pack_width _ span (compile_fit r xs .empty keysFit trivial) keyWord

open IntegerHeadlinePrimary PivotAccess in
private theorem install_fit {B : ℕ} (ws : List ℕ) (depth off : ℕ) (xs : List Mask)
    (h : off+xs.length ≤ B) : KeysFit B (install ws depth off xs).1 := by
  induction xs generalizing off with
  | nil => trivial
  | cons x xs ih =>
    simp only [install]
    apply insert_fit
    · simp only [Int.natAbs_natCast]
      have len : (x::xs).length = xs.length+1 := List.length_cons
      omega
    · apply ih
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

open IntegerHeadlinePrimary PivotAccess in
private theorem sorted_key_bound (ws : List ℕ) (xs : List Mask) (z : ℤ)
    (hz : z ∈ (IntegerHeadlinePrimary.keys ws xs).1) : z.natAbs ≤ ws.sum := by
  rw [IntegerHeadlinePrimary.keys, unique_mem, collect_value, SortCost.sort_output] at hz
  change z ∈ SortedDictionary.sorted id (xs.map (pivotKey ws)) at hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((SortedDictionary.sorted_perm id _).mem_iff.mp hz)
  exact PESSProof.Integer.selectedSum_le ws x

/-- The selected pivot row needs no new scalar-width premise beyond the
row's admitted size and the existing sum bit width. -/
theorem row_widths {n : ℕ} (ws : List ℕ) (r : ℕ) (xs : List PivotAccess.Mask)
    (room : storedWords ws.length (prepareRow ws r xs).1 ≤ capacity n)
    (bits : ws.sum.size ≤ IntegerRunResources.maxLen n) :
    let row := (prepareRow ws r xs).1
    (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n) := by
  simp only [storedWords,prepareRow,IntegerHeadlinePrimary.prepare,List.size_toArray] at room
  have split : trieWords (IntegerHeadlinePrimary.install ws ws.sum.size 0 xs).1 ≤ capacity n ∧
      trieWords (compile r (IntegerHeadlinePrimary.keys ws xs).1 .empty).1 ≤ capacity n ∧ xs.length≤capacity n := by omega
  constructor
  · apply pack_width _ split.1
    · exact install_fit ws _ 0 xs (by simpa using split.2.2)
    · exact (Nat.le_succ _).trans_lt (metadata_word n (capacity n) le_rfl)
  · apply compile_width r _ split.2.1 (sorted_key_bound ws xs)
    have base := Nat.lt_size_self ws.sum
    have width : ws.sum.size+1 ≤ wordBits n := by
      unfold wordBits
      unfold IntegerRunResources.maxLen at bits
      omega
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) width)
    rw [pow_succ]
    omega

/-- A leaf is a counted contiguous key interval. No key words are visited
while locating this interval. -/
structure Bucket where
  count : ℕ
  base : ℕ
  length : ℕ

def emptyBucket : Bucket := ⟨0,0,0⟩

def locate (read : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bucket
  | 0, _, base, length =>
    if length = 0 then emptyBucket else
      let head := read base
      if head%2=1 then ⟨head/2,base+1,length-1⟩ else emptyBucket
  | d+1, key, base, length =>
    if length = 0 then emptyBucket else
      let head := read base
      if head%2=1 then emptyBucket else
        let left := head/2
        if key%2=0 then locate read d (key/2) (base+1) left
        else locate read d (key/2) (base+1+left) (length-1-left)

def keys (read : ℕ → ℕ) (b : Bucket) : List ℤ :=
  (List.range b.length).map fun i => signedValue (read (b.base+i))

def content (read : ℕ → ℕ) (b : Bucket) : Cell := (b.count,keys read b)

private def View (read : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < xs.length), read (base+i) = xs[i]

private theorem view_head {read : ℕ → ℕ} {base : ℕ} {x : ℕ} {xs : List ℕ}
    (view : View read base (x::xs)) : read base = x := by
  have h := view 0 (by simp)
  change read (base+0) = x at h
  simpa using h

private theorem view_tail {read : ℕ → ℕ} {base : ℕ} {x : ℕ} {xs : List ℕ}
    (view : View read base (x::xs)) : View read (base+1) xs := by
  intro i h
  have got := view (i+1) (by simp; omega)
  change read (base+(i+1)) = xs[i] at got
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using got

private theorem view_left {read : ℕ → ℕ} {base : ℕ} {xs ys : List ℕ}
    (view : View read base (xs++ys)) : View read base xs := by
  intro i h
  rw [view i (by simp; omega),List.getElem_append_left h]

private theorem view_right {read : ℕ → ℕ} {base : ℕ} {xs ys : List ℕ}
    (view : View read base (xs++ys)) : View read (base+xs.length) ys := by
  intro i h
  have j : xs.length+i < (xs++ys).length := by simp; omega
  rw [Nat.add_assoc,view (xs.length+i) j,List.getElem_append_right (by omega)]
  simp

private theorem locate_empty (read : ℕ → ℕ) (d k base : ℕ) :
    locate read d k base 0 = emptyBucket := by cases d <;> simp [locate]

private theorem content_empty (read : ℕ → ℕ) : content read emptyBucket = (0,[]) := rfl

private theorem content_leaf (read : ℕ → ℕ) (base count : ℕ) (xs : List ℤ)
    (view : View read (base+1) (xs.map signedWord)) :
    content read ⟨count,base+1,xs.length⟩ = (count,xs) := by
  simp only [content,keys,Prod.mk.injEq,true_and]
  apply List.ext_getElem
  · simp
  · intro j hj hx
    simp only [List.getElem_map,List.getElem_range]
    rw [view j (by simpa using hx)]
    simp [signed_roundtrip]

private theorem follow_view (read : ℕ → ℕ) (d key base : ℕ) (t : Trie)
    (view : View read base (pack t)) :
    content read (locate read d key base (trieWords t)) = (follow d key t).1 := by
  induction d generalizing key base t with
  | zero =>
    cases t with
    | empty => simp [trieWords,locate,content_empty,follow,contents]
    | leaf c =>
      rcases c with ⟨count,xs⟩
      have hn : trieWords (.leaf (count,xs)) ≠ 0 := by simp [trieWords]
      have tag : (2*count+1)%2=1 := by omega
      have number : (2*count+1)/2=count := by omega
      simp only [locate,ite_eq_right hn,show read base = 2*count+1 from view_head view,
        ite_eq_left tag, number, follow, contents]
      have len : trieWords (.leaf (count,xs))-1=xs.length := by simp [trieWords]
      rw [len]
      exact content_leaf read base count xs (view_tail view)
    | branch l r =>
      have hn : trieWords (.branch l r) ≠ 0 := by simp [trieWords]
      have tag : (2*trieWords l)%2≠1 := by omega
      simp only [locate,ite_eq_right hn,show read base = 2*trieWords l from view_head view,
        ite_eq_right tag, content_empty, follow, contents]
  | succ d ih =>
    cases t with
    | empty => simp [locate,trieWords,content_empty,follow_empty]
    | leaf c =>
      rcases c with ⟨count,xs⟩
      have hn : trieWords (.leaf (count,xs)) ≠ 0 := by simp [trieWords]
      have tag : (2*count+1)%2=1 := by omega
      simp only [locate,ite_eq_right hn,show read base = 2*count+1 from view_head view,
        ite_eq_left tag, content_empty, follow, child, follow_empty]
    | branch l r =>
      have hn : trieWords (.branch l r) ≠ 0 := by simp [trieWords]
      have tag : (2*trieWords l)%2≠1 := by omega
      have number : (2*trieWords l)/2=trieWords l := by omega
      have right : trieWords (.branch l r)-1-trieWords l=trieWords r := by
        simp only [trieWords]; omega
      have tail : View read (base+1) (pack l++pack r) := view_tail view
      simp only [locate,ite_eq_right hn,show read base = 2*trieWords l from view_head view,
        ite_eq_right tag,number,right,follow,child,decide_eq_true_eq]
      by_cases even : key%2=0
      · simp only [even,ite_true]
        exact ih (key/2) (base+1) l (view_left tail)
      · simp only [even,ite_false]
        apply ih
        simpa only [pack_words] using view_right tail

noncomputable section

private def dataArray (t : Trie) : Array ℕ := (emit (layout t).1 []).1.toArray

private theorem dataArray_eq (t : Trie) : dataArray t = (pack t).toArray := by
  simp [dataArray,emit_value]

private def dataWord {n : ℕ} (t : Trie) (width : ∀ u ∈ pack t, u < 2^wordBits n) :
    Fin (pack t).length → Word n :=
  let data := dataArray t
  fun i =>
    have bound : i.val < data.size := by simp [data,dataArray_eq]
    ⟨data[i.val],by simpa [data,dataArray_eq] using width _ (List.get_mem (pack t) i)⟩

private theorem dataWord_value {n : ℕ} (t : Trie) (width : ∀ u ∈ pack t, u < 2^wordBits n)
    (i : Fin (pack t).length) : (dataWord t width i).val = (pack t).get i := by
  simp [dataWord,dataArray_eq]

/-- Retain exactly one word per trie node or stored signed key. The packed
buffer is produced by the two linear passes and supplies indexed data. -/
def save {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n)
    (width : ∀ u ∈ pack t, u < 2^wordBits n) : State n :=
  state.push (by simpa only [pack_words] using room) (dataWord t width)

/-- Read one physical arena word. Invalid numeric addresses are never
needed for a nonempty interval of a compiled trie. -/
def ordinaryRead {n : ℕ} (state : State n) (i : ℕ) : ℕ :=
  if h : i < state.live then (state.read ⟨i,h⟩).val else 0

theorem saves_exact {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n) :
    let saved := save state t room width
    saved.live = state.live+trieWords t ∧ saved.writes = state.writes+trieWords t := by
  simp only [save,State.push,pack_words,and_self]

private theorem view_saved {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n) :
    View (ordinaryRead (save state t room width)) state.live (pack t) := by
  let saved := save state t room width
  intro i hi
  let datum : Fin (pack t).length → Word n := dataWord t width
  have cap : state.live+(pack t).length ≤ capacity n := by simpa only [pack_words] using room
  have live : state.live+i < saved.live := by
    change state.live+i < state.live+(pack t).length
    omega
  change ordinaryRead saved (state.live+i) = _
  simp only [ordinaryRead,dite_eq_left live]
  change (saved.read (state.newCell cap datum ⟨i,hi⟩)).val = (pack t)[i]
  exact (congrArg Fin.val (state.read_new cap datum ⟨i,hi⟩)).trans (dataWord_value t width ⟨i,hi⟩)

/-- Lookups use the arena's compact metadata words. Reading a selected
bucket's key words returns the original trie result. -/
theorem lookup_saved {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n) (d key : ℕ) :
    let saved := save state t room width
    let read := ordinaryRead saved
    content read (locate read d key state.live (trieWords t)) = (follow d key t).1 :=
  follow_view _ _ _ _ _ (view_saved state t room width)

private theorem stable_read {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n)
    (i : ℕ) (old : i < state.live) :
    ordinaryRead (save state t room width) i = ordinaryRead state i := by
  have next : i < (save state t room width).live := by rw [(saves_exact state t room width).1]; omega
  simp only [ordinaryRead, dite_eq_left next, dite_eq_left old]
  exact congrArg Fin.val (state.read_old (by simpa only [pack_words] using room) (dataWord t width) ⟨i,old⟩)

section PairScope

variable {n : ℕ} (state : State n) (primary secondary : Trie)
variable (room : state.live+trieWords primary+trieWords secondary ≤ capacity n)
variable (pw : ∀ u ∈ pack primary, u < 2^wordBits n) (sw : ∀ u ∈ pack secondary, u < 2^wordBits n)

private def first := save state primary (by omega : state.live+trieWords primary ≤ capacity n) pw

private theorem first_live : (first state primary secondary room pw).live = state.live+trieWords primary :=
  (saves_exact state primary _ pw).1

/-- The selected primary and secondary dictionaries coexist in adjacent,
protected word regions. Subsequent reads use the same arena allocation. -/
def savePair := save (first state primary secondary room pw) secondary
  (by rw [first_live]; exact room) sw

theorem pair_peak : (savePair state primary secondary room pw sw).peak =
    max state.peak (state.live+trieWords primary+trieWords secondary) := by
  have peak₁ : (first state primary secondary room pw).peak = max state.peak (state.live+trieWords primary) := by
    simp only [first,save,State.push_peak,pack_words]
  unfold savePair
  simp only [save,State.push_peak,pack_words,peak₁,first_live,max_assoc]
  rw [max_eq_right (by omega : state.live+trieWords primary ≤ state.live+trieWords primary+trieWords secondary)]

theorem pair_writes : (savePair state primary secondary room pw sw).writes =
    state.writes+trieWords primary+trieWords secondary := by
  simp only [savePair,first,save,State.push_writes,pack_words]

private theorem primary_view : View (ordinaryRead (savePair state primary secondary room pw sw)) state.live (pack primary) := by
  intro i hi
  have old : state.live+i < (first state primary secondary room pw).live := by
    rw [first_live]
    rw [pack_words] at hi
    omega
  exact (stable_read (first state primary secondary room pw) secondary _ sw _ old).trans
    (view_saved state primary _ pw i hi)

private theorem secondary_view : View (ordinaryRead (savePair state primary secondary room pw sw))
    (state.live+trieWords primary) (pack secondary) := by
  rw [←first_live state primary secondary room pw]
  exact view_saved (first state primary secondary room pw) secondary _ sw

theorem pair_lookup (d₁ d₂ k₁ k₂ : ℕ) :
    let read := ordinaryRead (savePair state primary secondary room pw sw)
    content read (locate read d₁ k₁ state.live (trieWords primary)) = (follow d₁ k₁ primary).1 ∧
    content read (locate read d₂ k₂ (state.live+trieWords primary) (trieWords secondary)) =
      (follow d₂ k₂ secondary).1 :=
  ⟨follow_view _ _ _ _ _ (primary_view state primary secondary room pw sw),
    follow_view _ _ _ _ _ (secondary_view state primary secondary room pw sw)⟩

end PairScope

/-- The selected key is an indexed ordinary read from the leaf interval. -/
def atRank (read : ℕ → ℕ) (b : Bucket) (k : ℕ) : Option ℤ :=
  if k<b.length then some (signedValue (read (b.base+k))) else none

private theorem atRank_eq (read : ℕ → ℕ) (b : Bucket) (k : ℕ) :
    atRank read b k = (keys read b)[k]? := by
  by_cases hk : k<b.length
  · simp [atRank,hk,keys]
  · simp [atRank,hk,keys]

/-- The saved secondary trie returns the same ranked key as the sort-built
original trie, using one direct key read after the branch traversal. -/
def lookupKeyArena {n : ℕ} (state : State n) (base length r cap k : ℕ) (v : ℤ) : Option ℤ :=
  let read := ordinaryRead state
  let b := locate read r.size (address r v) base length
  if b.count ≤ cap ∧ k < cap then atRank read b k else none

theorem lookupKey_saved {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n)
    (r cap k : ℕ) (v : ℤ) :
    lookupKeyArena (save state t room width) state.live (trieWords t) r cap k v = (lookupKey r cap k v t).1 := by
  have found := lookup_saved state t room width r.size (address r v)
  simp only [lookupKeyArena, lookupKey, atRank_eq, readRank_value]
  let read := ordinaryRead (save state t room width)
  let b := locate read r.size (address r v) state.live (trieWords t)
  change (if (content read b).1 ≤ cap ∧ k < cap then (content read b).2[k]? else none) = _
  rw [show content read b = _ from found]
  split <;> rfl

/-- The measured primary lookup traverses the compact trie and reads only
the selected pivot mask index. -/
def primaryLookupArena {n : ℕ} (state : State n) (base length : ℕ)
    (p : IntegerHeadlinePrimary.Prepared) (v : ℤ) : Option PivotAccess.Mask :=
  if 0 ≤ v ∧ v ≤ (p.limit : ℤ) then
    let read := ordinaryRead state
    let b := locate read p.depth v.toNat base length
    (atRank read b 0).bind fun i => p.data[i.toNat]?
  else none

private theorem primary_lookup_eq {n : ℕ} (state : State n) (base length : ℕ)
    (p : IntegerHeadlinePrimary.Prepared) (v : ℤ)
    (agree : let read := ordinaryRead state
      content read (locate read p.depth v.toNat base length) = (follow p.depth v.toNat p.t).1) :
    primaryLookupArena state base length p v = (IntegerHeadlinePrimary.lookup p v).1 := by
  simp only [primaryLookupArena,IntegerHeadlinePrimary.lookup,IntegerHeadlinePrimary.get,atRank_eq]
  split_ifs with range
  · let read := ordinaryRead state
    let b := locate read p.depth v.toNat base length
    change ((content read b).2[0]?).bind _ = _
    rw [show content read b = _ from agree]
    have first (xs : List ℤ) : xs[0]? = xs.head? := by cases xs <;> rfl
    rw [first]
  · rfl

/-- The retained primary and secondary regions for an actual row supply the
same dense lookup. The rank read can address the packed leaf directly. -/
def rowLookupArena {n : ℕ} (state : State n) (base : ℕ) (row : Row) (r cap rank : ℕ) (v : ℤ) :
    Option PivotAccess.Mask :=
  (lookupKeyArena state (base+trieWords row.primary.t) (trieWords row.secondary) r cap rank v).bind
    (primaryLookupArena state base (trieWords row.primary.t) row.primary)

theorem row_lookup_saved {n : ℕ} (state : State n) (row : Row)
    (room : state.live+trieWords row.primary.t+trieWords row.secondary ≤ capacity n)
    (pw : ∀ u ∈ pack row.primary.t, u < 2^wordBits n)
    (sw : ∀ u ∈ pack row.secondary, u < 2^wordBits n) (r cap rank : ℕ) (v : ℤ) :
    let saved := savePair state row.primary.t row.secondary room pw sw
    rowLookupArena saved state.live row r cap rank v =
      (IntegerHeadlinePrimary.lookupBoth row.primary row.secondary r cap rank v).1 := by
  let saved := savePair state row.primary.t row.secondary room pw sw
  let read := ordinaryRead saved
  let b := locate read r.size (address r v) (state.live+trieWords row.primary.t) (trieWords row.secondary)
  have getKey : lookupKeyArena saved (state.live+trieWords row.primary.t) (trieWords row.secondary) r cap rank v =
      (lookupKey r cap rank v row.secondary).1 := by
    have agree := (pair_lookup state row.primary.t row.secondary room pw sw 0 r.size 0 (address r v)).2
    simp only [lookupKeyArena,lookupKey,atRank_eq,readRank_value]
    change (if (content read b).1 ≤ cap ∧ rank < cap then (content read b).2[rank]? else none) = _
    rw [show content read b = _ from agree]
    split <;> rfl
  have getMask (target : ℤ) :
      primaryLookupArena saved state.live (trieWords row.primary.t) row.primary target =
        (IntegerHeadlinePrimary.lookup row.primary target).1 :=
    primary_lookup_eq saved _ _ row.primary target
      (pair_lookup state row.primary.t row.secondary room pw sw row.primary.depth 0 target.toNat 0).1
  change (rowLookupArena saved state.live row r cap rank v) = _
  simp only [rowLookupArena,getKey,IntegerHeadlinePrimary.lookupBoth]
  cases (lookupKey r cap rank v row.secondary).1 <;> simp [getMask]

/-- The modeled two-pass traversal, materialized packed buffer and ordinary
writes into the arena all carry only a linear setup charge. -/
theorem setup_bound {n : ℕ} (state : State n) (t : Trie)
    (room : state.live+trieWords t ≤ capacity n) (width : ∀ u ∈ pack t, u < 2^wordBits n) :
    let saved := save state t room width
    (layout t).2.2+(emit (layout t).1 []).2+2*(dataArray t).size+(saved.writes-state.writes) ≤
      11*trieWords t+2 := by
  dsimp only
  rw [(saves_exact state t room width).2,dataArray_eq, List.size_toArray, pack_words]
  have cost := layout_work t []
  omega

private def rowWords (row : Row) : ℕ := trieWords row.primary.t+trieWords row.secondary

def bankWords (rows : List Row) : ℕ := (rows.map rowWords).sum

private def bankSpec : List Row → List ℕ
  | [] => []
  | row::rows => (pack row.primary.t++pack row.secondary)++bankSpec rows

private theorem bank_length (rows : List Row) : (bankSpec rows).length = bankWords rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [bankSpec,bankWords,rowWords,pack_words,ih,Nat.add_assoc]

private def emitBank : List Row → List ℕ
  | [] => []
  | row::rows => (emit (layout row.primary.t).1 (emit (layout row.secondary).1 (emitBank rows)).1).1

private theorem emitBank_value (rows : List Row) : emitBank rows = bankSpec rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [emitBank,emit_value,bankSpec,ih,List.append_assoc]

private theorem bank_width {n : ℕ} (rows : List Row)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) :
    ∀ x∈bankSpec rows,x<2^wordBits n := by
  induction rows with
  | nil => simp [bankSpec]
  | cons r rs ih =>
    intro x hx
    have this := width r (by simp)
    simp only [bankSpec,List.mem_append] at hx
    rcases hx with (hp|hs)|tail
    · exact this.1 x hp
    · exact this.2 x hs
    · exact ih (fun row mem => width row (List.mem_cons_of_mem _ mem)) x tail

private def offset : List Row → ℕ → ℕ
  | [], _ => 0
  | _::_, 0 => 0
  | r::rs, i+1 => rowWords r+offset rs i

private theorem bank_view (read : ℕ → ℕ) (rows : List Row) (base : ℕ)
    (view : View read base (bankSpec rows)) (i : Fin rows.length) :
    View read (base+offset rows i.val) (pack (rows.get i).primary.t++pack (rows.get i).secondary) := by
  induction rows generalizing base with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change View read (base+0) (pack r.primary.t++pack r.secondary)
      rw [Nat.add_zero]
      exact view_left view
    · have tail : View read (base+rowWords r) (bankSpec rs) := by
        simpa [rowWords,pack_words] using view_right (xs:=pack r.primary.t++pack r.secondary) view
      have row := ih (base+rowWords r) tail j
      change View read (base+(rowWords r+offset rs j.val)) (pack (rs.get j).primary.t++pack (rs.get j).secondary)
      rwa [←Nat.add_assoc]

private def bankWordArray (rows : List Row) : Array ℕ := (emitBank rows).toArray

private theorem bankWordArray_eq (rows : List Row) : bankWordArray rows = (bankSpec rows).toArray := by
  simp [bankWordArray,emitBank_value]

private def bankDatum {n : ℕ} (rows : List Row) (width : ∀ x∈bankSpec rows,x<2^wordBits n) :
    Fin (bankSpec rows).length → Word n :=
  let a := bankWordArray rows
  fun i =>
    have bound : i.val<a.size := by simp [a,bankWordArray_eq]
    ⟨a[i.val],by simpa [a,bankWordArray_eq] using width _ (List.get_mem (bankSpec rows) i)⟩

/-- Write the exact selected dictionary's trie bank in one region. The
offsets are shared by all lookups of the table. -/
def saveBank {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) : State n :=
  state.push (by simpa only [bank_length] using room) (bankDatum rows (bank_width rows width))

theorem bank_footprint {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) :
    let saved := saveBank state rows room width
    saved.live = state.live+bankWords rows ∧ saved.writes = state.writes+bankWords rows ∧
    saved.peak = max state.peak (state.live+bankWords rows) := by
  simp only [saveBank,State.push,bank_length]
  trivial

private theorem bank_saved_view {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) :
    View (ordinaryRead (saveBank state rows room width)) state.live (bankSpec rows) := by
  intro i hi
  let arena := saveBank state rows room width
  let value := bankDatum rows (bank_width rows width)
  have cap : state.live+(bankSpec rows).length ≤ capacity n := by simpa only [bank_length] using room
  have live : state.live+i < arena.live := by
    change state.live+i < state.live+(bankSpec rows).length
    omega
  change ordinaryRead arena (state.live+i) = _
  rw [ordinaryRead,dite_eq_left live]
  change (arena.read (state.newCell cap value ⟨i,hi⟩)).val = _
  exact (congrArg Fin.val (state.read_new cap value ⟨i,hi⟩)).trans (by
    simp [value,bankDatum,bankWordArray_eq])

/-- Every saved row is reachable from the single arena and uses the exact
physical offsets of both packed tries. -/
theorem bank_lookup {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) (i : Fin rows.length) (r cap rank : ℕ) (v : ℤ) :
    rowLookupArena (saveBank state rows room width) (state.live+offset rows i.val) (rows.get i) r cap rank v =
      (IntegerHeadlinePrimary.lookupBoth (rows.get i).primary (rows.get i).secondary r cap rank v).1 := by
  let arena := saveBank state rows room width
  let read := ordinaryRead arena
  let base := state.live+offset rows i.val
  let row := rows.get i
  have both : View read base (pack row.primary.t++pack row.secondary) :=
    bank_view read rows state.live (bank_saved_view state rows room width) i
  have first : View read base (pack row.primary.t) := view_left both
  have second : View read (base+trieWords row.primary.t) (pack row.secondary) := by
    simpa only [pack_words] using view_right both
  let b := locate read r.size (address r v) (base+trieWords row.primary.t) (trieWords row.secondary)
  have getKey : lookupKeyArena arena (base+trieWords row.primary.t) (trieWords row.secondary) r cap rank v =
      (lookupKey r cap rank v row.secondary).1 := by
    have actual := follow_view read r.size (address r v) (base+trieWords row.primary.t) row.secondary second
    simp only [lookupKeyArena,lookupKey,atRank_eq,readRank_value]
    change (if (content read b).1 ≤ cap ∧ rank < cap then (content read b).2[rank]? else none) = _
    rw [show content read b = _ from actual]
    split <;> rfl
  have getMask (target : ℤ) : primaryLookupArena arena base (trieWords row.primary.t) row.primary target =
      (IntegerHeadlinePrimary.lookup row.primary target).1 :=
    primary_lookup_eq arena _ _ row.primary target
      (follow_view _ _ _ _ _ first)
  change rowLookupArena arena base row r cap rank v = _
  simp only [rowLookupArena,getKey,IntegerHeadlinePrimary.lookupBoth]
  cases (lookupKey r cap rank v row.secondary).1 with
  | none => rfl
  | some target => exact getMask target

structure CachedRow where
  primaryBase : ℕ
  primaryWords : ℕ
  secondaryBase : ℕ
  secondaryWords : ℕ
  primaryLimit : ℕ
  primaryDepth : ℕ
  masks : Array PivotAccess.Mask
  early : Option PivotAccess.MaskPair

private def descriptor (base : ℕ) (row : Row) : CachedRow :=
  let primaryWords := trieWords row.primary.t
  let secondaryWords := trieWords row.secondary
  ⟨base,primaryWords,base+primaryWords,secondaryWords,row.primary.limit,row.primary.depth,row.primary.data,row.early⟩

private def describeBank (base : ℕ) : List Row → List CachedRow
  | [] => []
  | row::rs =>
    let cached := descriptor base row
    cached :: describeBank (cached.secondaryBase+cached.secondaryWords) rs

theorem describe_length (base : ℕ) (rows : List Row) : (describeBank base rows).length = rows.length := by
  induction rows generalizing base with
  | nil => rfl
  | cons r rs ih => simp [describeBank,ih]

private theorem describe_get (base : ℕ) (rows : List Row) (i : Fin rows.length) :
    (describeBank base rows).get (Fin.cast (describe_length base rows).symm i) =
      descriptor (base+offset rows i.val) (rows.get i) := by
  induction rows generalizing base with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change descriptor base r = descriptor (base+0) r
      rw [Nat.add_zero]
    · have eq := ih (base+trieWords r.primary.t+trieWords r.secondary) j
      change (describeBank (base+trieWords r.primary.t+trieWords r.secondary) rs).get
        (Fin.cast (describe_length _ rs).symm j) = descriptor (base+(rowWords r+offset rs j.val)) (rs.get j)
      simpa only [rowWords,Nat.add_assoc] using eq

/-- The measured lookup needs only the primary header offsets and mask
array. The logical fixture in the descriptor contains no retained trie. -/
def primaryCached {n : ℕ} (state : State n) (row : CachedRow) (v : ℤ) :=
  primaryLookupArena state row.primaryBase row.primaryWords
    ⟨row.primaryLimit,row.primaryDepth,.empty,row.masks⟩ v

/-- The dense lookup reads two cached intervals. All branch and rank reads
run against the already allocated arena, with no subtree-size recount. -/
def rowCached {n : ℕ} (state : State n) (row : CachedRow) (r cap rank : ℕ) (v : ℤ) :=
  (lookupKeyArena state row.secondaryBase row.secondaryWords r cap rank v).bind
    (primaryCached state row)

/-- Cache the directly indexable row descriptors as part of constructing
one arena-backed trie bank. The old trie nodes need no lookup references. -/
def prepareBank {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) : State n × Array CachedRow :=
  (saveBank state rows room width,(describeBank state.live rows).toArray)

theorem cached_lookup {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) (i : Fin rows.length) (r cap rank : ℕ) (v : ℤ) :
    let bank := prepareBank state rows room width
    let j : Fin bank.2.size := ⟨i.val,by simp [bank,prepareBank,describe_length]⟩
    rowCached bank.1 bank.2[j] r cap rank v =
      (IntegerHeadlinePrimary.lookupBoth (rows.get i).primary (rows.get i).secondary r cap rank v).1 := by
  have cached := describe_get state.live rows i
  dsimp only [prepareBank]
  change rowCached (saveBank state rows room width)
    ((describeBank state.live rows).get (Fin.cast (describe_length state.live rows).symm i)) r cap rank v = _
  rw [cached]
  exact bank_lookup state rows room width i r cap rank v

/-- The measured lookup has the same exact-integer pivot result on the
same saved primary interval, with only the cached descriptor in hand. -/
theorem cached_primary_lookup {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) (i : Fin rows.length) (v : ℤ) :
    let bank := prepareBank state rows room width
    let j : Fin bank.2.size := ⟨i.val,by simp [bank,prepareBank,describe_length]⟩
    primaryCached bank.1 bank.2[j] v = (IntegerHeadlinePrimary.lookup (rows.get i).primary v).1 := by
  have cached := describe_get state.live rows i
  dsimp only [prepareBank]
  change primaryCached (saveBank state rows room width)
    ((describeBank state.live rows).get (Fin.cast (describe_length state.live rows).symm i)) v = _
  rw [cached]
  let arena := saveBank state rows room width
  let read := ordinaryRead arena
  let base := state.live+offset rows i.val
  let row := rows.get i
  have both : View read base (pack row.primary.t++pack row.secondary) :=
    bank_view read rows state.live (bank_saved_view state rows room width) i
  exact primary_lookup_eq arena base _ row.primary v (follow_view _ _ _ _ _ (view_left both))

/-- The original dictionary layout also leaves room for the eight cached
fields and one ordinary array slot per selected trie row. -/
theorem bank_layout (h : ℕ) (rows : List Row) :
    bankWords rows+9*rows.length ≤ (rows.map (fun row => storedWords h row+2)).sum := by
  induction rows with
  | nil => simp [bankWords]
  | cons row rows ih =>
    simp only [bankWords,List.length_cons,List.map_cons,List.sum_cons,storedWords,rowWords] at *
    omega

/-- A later scope preserves a live trie prefix while appending counters or
other ordinary words to the same arena. -/
structure Retains {n : ℕ} (before after : State n) : Prop where
  live : before.live ≤ after.live
  value : ∀ i : Fin before.live, after.read (Fin.castLE live i) = before.read i

private theorem retains_read {n : ℕ} {a b : State n} (kept : Retains a b) (i : ℕ) (valid : i<a.live) :
    ordinaryRead b i = ordinaryRead a i := by
  have next := valid.trans_le kept.live
  simp only [ordinaryRead,dite_eq_left next,dite_eq_left valid]
  exact congrArg Fin.val (kept.value ⟨i,valid⟩)

/-- Read the cached measured trie from the latest arena, including after
its correction counter region has been appended. -/
theorem cached_primary_after {n : ℕ} (state after : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) (kept : Retains (prepareBank state rows room width).1 after)
    (i : Fin rows.length) (v : ℤ) :
    let bank := prepareBank state rows room width
    let j : Fin bank.2.size := ⟨i.val,by simp [bank,prepareBank,describe_length]⟩
    primaryCached after bank.2[j] v = (IntegerHeadlinePrimary.lookup (rows.get i).primary v).1 := by
  have cached := describe_get state.live rows i
  dsimp only [prepareBank]
  change primaryCached after
    ((describeBank state.live rows).get (Fin.cast (describe_length state.live rows).symm i)) v = _
  rw [cached]
  have view : View (ordinaryRead after) state.live (bankSpec rows) := by
    intro j valid
    have inside : state.live+j < (prepareBank state rows room width).1.live := by
      change state.live+j < (saveBank state rows room width).live
      rw [(bank_footprint state rows room width).1]
      rw [bank_length] at valid
      omega
    exact (retains_read kept _ inside).trans (bank_saved_view state rows room width j valid)
  let base := state.live+offset rows i.val
  let row := rows.get i
  have both : View (ordinaryRead after) base (pack row.primary.t++pack row.secondary) :=
    bank_view _ rows state.live view i
  exact primary_lookup_eq after base _ row.primary v (follow_view _ _ _ _ _ (view_left both))

/-- Use both cached dense tries from an arena that has since retained
additional scoped words. The cached offsets continue to address the
original selected row. -/
theorem cached_lookup_after {n : ℕ} (state after : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) (kept : Retains (prepareBank state rows room width).1 after)
    (i : Fin rows.length) (r cap rank : ℕ) (v : ℤ) :
    let bank := prepareBank state rows room width
    let j : Fin bank.2.size := ⟨i.val,by simp [bank,prepareBank,describe_length]⟩
    rowCached after bank.2[j] r cap rank v =
      (IntegerHeadlinePrimary.lookupBoth (rows.get i).primary (rows.get i).secondary r cap rank v).1 := by
  have cached := describe_get state.live rows i
  dsimp only [prepareBank]
  change rowCached after
    ((describeBank state.live rows).get (Fin.cast (describe_length state.live rows).symm i)) r cap rank v = _
  rw [cached]
  have view : View (ordinaryRead after) state.live (bankSpec rows) := by
    intro j valid
    have inside : state.live+j < (prepareBank state rows room width).1.live := by
      change state.live+j < (saveBank state rows room width).live
      rw [(bank_footprint state rows room width).1]
      rw [bank_length] at valid
      omega
    exact (retains_read kept _ inside).trans (bank_saved_view state rows room width j valid)
  let base := state.live+offset rows i.val
  let row := rows.get i
  let read := ordinaryRead after
  have both : View read base (pack row.primary.t++pack row.secondary) := bank_view _ rows state.live view i
  have first : View read base (pack row.primary.t) := view_left both
  have second : View read (base+trieWords row.primary.t) (pack row.secondary) := by
    simpa only [pack_words] using view_right both
  let b := locate read r.size (address r v) (base+trieWords row.primary.t) (trieWords row.secondary)
  have getKey : lookupKeyArena after (base+trieWords row.primary.t) (trieWords row.secondary) r cap rank v =
      (lookupKey r cap rank v row.secondary).1 := by
    have actual := follow_view read r.size (address r v) (base+trieWords row.primary.t) row.secondary second
    simp only [lookupKeyArena,lookupKey,atRank_eq,readRank_value]
    change (if (content read b).1 ≤ cap ∧ rank < cap then (content read b).2[rank]? else none) = _
    rw [show content read b = _ from actual]
    split <;> rfl
  have getMask (target : ℤ) : primaryLookupArena after base (trieWords row.primary.t) row.primary target =
      (IntegerHeadlinePrimary.lookup row.primary target).1 :=
    primary_lookup_eq after _ _ row.primary target (follow_view _ _ _ _ _ first)
  change rowLookupArena after base row r cap rank v = _
  simp only [rowLookupArena,getKey,IntegerHeadlinePrimary.lookupBoth]
  cases (lookupKey r cap rank v row.secondary).1 with
  | none => rfl
  | some target => exact getMask target

end
/-- Count a tag, a leaf count and its borrowed key-list pointer. A branch
holds a tag, its left-width counter and two pointers. Empty layouts share
a distinguished immediate tag. -/
def layoutSlots : Layout → ℕ
  | .empty => 0
  | .leaf _ _ => 3
  | .branch _ left right => 4+layoutSlots left+layoutSlots right

theorem layout_slots_le (t : Trie) : layoutSlots (layout t).1 ≤ 4*trieWords t := by
  induction t with
  | empty => rfl
  | leaf c =>
    rcases c with ⟨count,keys⟩
    simp [layoutSlots,layout,trieWords]
    omega
  | branch left right hl hr =>
    simp only [layoutSlots,layout,trieWords]
    omega

/-- The emitted list has exactly one new two-word node for each packed
word. The list passed into emission stays live and is shared at its tail. -/
theorem emission_staging_words (t : Trie) (tail : List ℕ) :
    layoutSlots (layout t).1+2*((emit (layout t).1 tail).1.length-tail.length) ≤ 6*trieWords t := by
  rw [emit_value,List.length_append,pack_words]
  have paid := layout_slots_le t
  omega

private def cachedShapes (rows : List Row) : ℕ :=
  (rows.map fun row => layoutSlots (layout row.primary.t).1+layoutSlots (layout row.secondary).1).sum

private theorem cached_shapes_le (rows : List Row) : cachedShapes rows ≤ 4*bankWords rows := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    have l := layout_slots_le row.primary.t
    have r := layout_slots_le row.secondary
    change layoutSlots (layout row.primary.t).1+layoutSlots (layout row.secondary).1+cachedShapes rows ≤
      4*(trieWords row.primary.t+trieWords row.secondary+bankWords rows)
    omega

/-- Keep each cached traversal layout, the two-word emitted list nodes and
their one-word array copy. Keep both versions of the descriptor tape.
Descriptor records have eight fields, and the list and array add three. -/
def bankStagingWords (rows : List Row) : ℕ :=
  cachedShapes rows+3*bankWords rows+11*rows.length

theorem bank_staging_le (h : ℕ) (rows : List Row) :
    bankStagingWords rows ≤ 7*(rows.map (fun row => storedWords h row+2)).sum := by
  have layouts := cached_shapes_le rows
  have saved := bank_layout h rows
  unfold bankStagingWords
  omega

/-- Use the very list and arrays in `saveBank` and `prepareBank`.
A cached descriptor borrows its original mask array and early witness. -/
noncomputable def bankTemporaryWords {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) : ℕ :=
  cachedShapes rows+2*(emitBank rows).length+(bankWordArray rows).size+
    10*(describeBank state.live rows).length+(prepareBank state rows room width).2.size

theorem bank_temporary_eq {n : ℕ} (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) :
    bankTemporaryWords state rows room width = bankStagingWords rows := by
  simp only [bankTemporaryWords,bankStagingWords,prepareBank,emitBank_value,bankWordArray_eq,
    List.size_toArray,bank_length,describe_length]
  omega

/-- All temporary arrays may coexist with the traversal layouts, their
source lists, the retained row dictionary and the initialized arena. -/
theorem bank_temporary_le {n : ℕ} (h : ℕ) (state : State n) (rows : List Row)
    (room : state.live+bankWords rows ≤ capacity n)
    (width : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n)) :
    bankTemporaryWords state rows room width ≤ 7*(rows.map (fun row => storedWords h row+2)).sum := by
  rw [bank_temporary_eq]
  exact bank_staging_le h rows

end PESS.ConcreteAllocatorTrie
