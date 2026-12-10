import Analysis.ConcreteAllocator
import Analysis.ConcreteAllocatorRAMSort
import Historical.IntegerRunResourcesTerminal
import Historical.IntegerSortMemory

/-! Retain the dense terminal's sort keys and masks as fixed-width words.
The stable merge sort works on ordinary row addresses, and its final
ordered index tape refers to the same packed records. -/
namespace PESS.ConcreteAllocatorSort
open ConcreteAllocator IntegerWordArena IntegerRunResources PivotAccess

noncomputable section

private def packMask : Mask → ℕ
  | [] => 0
  | b::bs => 2*packMask bs+b.toNat

private def unpackMask : ℕ → ℕ → Mask
  | 0, _ => []
  | n+1, mask => (decide (mask%2=1))::unpackMask n (mask/2)

private theorem pack_bound (mask : Mask) : packMask mask < 2^mask.length := by
  induction mask with
  | nil => decide
  | cons b bs ih =>
    rw [packMask,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem unpack_pack (mask : Mask) : unpackMask mask.length (packMask mask) = mask := by
  induction mask with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,packMask,unpackMask]
    have rest : (2*packMask bs+b.toNat)/2=packMask bs := by
      cases b <;> simp
      omega
    have head : decide ((2*packMask bs+b.toNat)%2=1)=b := by cases b <;> simp
    rw [rest,head,ih]

/-- The nonnegative decorated key, the mask length, and the packed mask
occupy one word each. -/
def RowFits (n : ℕ) (e : Entry) : Prop :=
  (0≤e.1 ∧ e.1.toNat < 2^wordBits n) ∧ e.2.length ≤ wordBits n

private theorem length_word (n : ℕ) (length : ℕ) (fits : length ≤ wordBits n) :
    length < 2^wordBits n := fits.trans_lt Nat.lt_two_pow_self

private def rowWords {n : ℕ} (e : Entry) (fits : RowFits n e) (j : Fin 3) : Word n :=
  if j.val=0 then ⟨e.1.toNat,fits.1.2⟩
  else if j.val=1 then ⟨e.2.length,length_word n e.2.length fits.2⟩
  else ⟨packMask e.2,(pack_bound e.2).trans_le (Nat.pow_le_pow_right (by decide) fits.2)⟩

variable {n : ℕ} (state : State n) (entries : Array Entry)

private def payload (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    Fin (entries.size*3) → Word n := fun i =>
  let ⟨r,j⟩ := finProdFinEquiv.symm i
  rowWords entries[r] (fits r) j

/-- Physically write the undecorated input tape's sort records once. -/
def save (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :=
  state.push room (payload entries fits)

private def readWord (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (i : Fin entries.size) (j : Fin 3) : Word n :=
  let saved := save state entries room fits
  saved.read (state.newCell room (payload entries fits) (finProdFinEquiv (i,j)))

/-- Read the original key and mask of a typed sort record. -/
def readEntry (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (i : Fin entries.size) : Entry :=
  ((readWord state entries room fits i 0).val,
    unpackMask (readWord state entries room fits i 1).val (readWord state entries room fits i 2).val)

theorem read_entry (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (i : Fin entries.size) :
    readEntry state entries room fits i = entries[i] := by
  have atField (j : Fin 3) : readWord state entries room fits i j = rowWords entries[i] (fits i) j := by
    simp only [readWord,save,State.read_new,payload,Equiv.symm_apply_apply]
  simp only [readEntry,atField]
  change ((entries[i].1.toNat:ℤ),unpackMask entries[i].2.length (packMask entries[i].2)) = entries[i]
  rw [unpack_pack,Int.toNat_of_nonneg (fits i).1.1]

theorem writes_exact (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    (save state entries room fits).writes = state.writes+entries.size*3 := rfl

private def readKey (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (i : Fin entries.size) : ℤ :=
  (readWord state entries room fits i 0).val

private def frozenField (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (frozen : State n)
    (retained : (save state entries room fits).live ≤ frozen.live)
    (i : Fin entries.size) (j : Fin 3) : Word n :=
  let addr := state.newCell room (payload entries fits) (finProdFinEquiv (i,j))
  frozen.read (Fin.castLE retained addr)

private def orderInRAM (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (records : State n)
    (retained : (save state entries room fits).live ≤ records.live) :
    ConcreteAllocatorRAM.Measured (List (Fin entries.size)) :=
  let key (i : Fin entries.size) : ℤ := (frozenField state entries room fits records retained i 0).val
  ConcreteAllocatorRAM.sort (fun i j => decide (key i ≤ key j)) (List.finRange entries.size)

private def orderWith (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (records : State n)
    (retained : (save state entries room fits).live ≤ records.live) : List (Fin entries.size) × ℕ :=
  let run := orderInRAM state entries room fits records retained
  (run.value,run.count)

private theorem orderWith_eq (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (records : State n)
    (retained : (save state entries room fits).live ≤ records.live) :
    let key (i : Fin entries.size) : ℤ := (frozenField state entries room fits records retained i 0).val
    orderWith state entries room fits records retained =
      SortCost.sortWithCost (fun i j => decide (key i ≤ key j)) (List.finRange entries.size) := by
  exact ConcreteAllocatorRAM.sort_value _ _

/-- Compare original keys through the retained record arena and return the
stable ordered list of row addresses. -/
def order (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) : List (Fin entries.size) × ℕ :=
  let records := save state entries room fits
  orderWith state entries room fits records le_rfl

private theorem order_value_cost (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    ((order state entries room fits).1.map (readEntry state entries room fits),
      (order state entries room fits).2) = SortCost.sortWithCost byKey entries.toList := by
  let read := readEntry state entries room fits
  have all : (List.finRange entries.size).map read = entries.toList := by
    apply List.ext_getElem
    · simp
    · intro j hj ht
      simp only [List.getElem_map,List.getElem_finRange]
      dsimp only [read]
      rw [read_entry]
      rfl
  unfold order
  rw [orderWith_eq]
  rw [←all]
  exact ConcreteAllocatorRAM.sort_map read byKey (List.finRange entries.size)

theorem order_value (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    (order state entries room fits).1.map (readEntry state entries room fits) =
      (SortCost.sortWithCost byKey entries.toList).1 :=
  congrArg Prod.fst (order_value_cost state entries room fits)

/-- The order tape has one address for each original record. -/
theorem order_length (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    (order state entries room fits).1.length = entries.size := by
  simp [order,orderWith_eq,SortCost.sort_length]

open ConcreteAllocatorRAM in
/-- Additional mutable ordinary cells in the packed sort invocation while
the retained arena and borrowed entry array stay live. Count construction
of the input address list, merge/split transients, and the index-array
copy with its source list still allocated. -/
def sortFootprint (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) : Traffic :=
  let run := orderInRAM state entries room fits (save state entries room fits) le_rfl
  let staged := materialize run.value
  ((⟨entries.size,2*entries.size⟩ : Traffic).append run.traffic).append staged.2

open ConcreteAllocatorRAM in
/-- Frame writes and both index representations are paid by a constant
multiple of the exact old comparison count and a linear address charge. -/
theorem sort_footprint_paid (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    (sortFootprint state entries room fits).work ≤
      20*(SortCost.sortWithCost byKey entries.toList).2+6*entries.size+6 := by
  let key (i : Fin entries.size) : ℤ :=
    (frozenField state entries room fits (save state entries room fits) le_rfl i 0).val
  let run := orderInRAM state entries room fits (save state entries room fits) le_rfl
  have count := congrArg Prod.snd (order_value_cost state entries room fits)
  have old := congrArg Prod.snd (orderWith_eq state entries room fits (save state entries room fits) le_rfl)
  change run.count = (SortCost.sortWithCost byKey entries.toList).2 at count
  change run.count = (SortCost.sortWithCost (fun i j => decide (key i ≤ key j)) _).2 at old
  have paid := ConcreteAllocatorRAM.sort_traffic (fun i j => decide (key i ≤ key j)) (List.finRange entries.size)
  change run.traffic.work ≤ _ at paid
  rw [←old,count] at paid
  have len : run.value.length=entries.size := order_length state entries room fits
  change (((⟨entries.size,2*entries.size⟩ : Traffic).append run.traffic).append
    (materialize run.value).2).work ≤ _
  rw [materialize_traffic,len]
  simp only [Traffic.append,Traffic.work] at *
  omega

private def indexWord {m n : ℕ} (size : m ≤ capacity n) (i : Fin m) : Word n :=
  ⟨i.val,(i.isLt.trans_le size).trans ((Nat.lt_size_self (capacity n)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))⟩

variable {m : ℕ} (input : State n) (addresses : Array (Fin m))

/-- Keep the sorted tape as ordinary array indices alongside the packed
record region. The key and mask payload is shared. -/
def saveOrder (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n) :=
  input.push room (fun i : Fin addresses.size => indexWord range addresses[i])

theorem read_order (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n)
    (i : Fin addresses.size) :
    ((saveOrder input addresses room range).read
      (input.newCell room (fun j : Fin addresses.size => indexWord range addresses[j]) i)).val = addresses[i].val := by
  exact congrArg Fin.val (input.read_new room (fun j : Fin addresses.size => indexWord range addresses[j]) i)

/-- The retained record array and sorted address tape coexist in one arena.
The original live prefix and both record fields stay addressable. -/
theorem simultaneous (room : state.live+entries.size*3+entries.size ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) :
    let records := save state entries (by omega) fits
    let addresses := (order state entries (by omega) fits).1.toArray
    let saved := saveOrder records addresses (by
      rw [List.size_toArray,order_length]
      exact room) (by omega)
    saved.live = state.live+4*entries.size ∧ saved.writes = state.writes+4*entries.size ∧
      saved.peak = max state.peak (state.live+4*entries.size) := by
  simp only [saveOrder,save,State.push,List.size_toArray,order_length]
  constructor
  · omega
  · constructor
    · omega
    · rw [max_assoc,max_eq_right (by omega : state.live+entries.size*3 ≤ state.live+entries.size*3+entries.size)]
      congr 1
      omega

private def tapeWith (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n)
    (packed : State n) (same : packed = saveOrder input addresses room range) : List (Fin m) :=
  have cap : (saveOrder input addresses room range).live ≤ packed.live := by rw [same]
  (List.finRange addresses.size).map fun i =>
    let address := input.newCell room (fun j : Fin addresses.size => indexWord range addresses[j]) i
    ⟨(packed.read (Fin.castLE cap address)).val, by
      subst packed
      change ((saveOrder input addresses room range).read address).val < m
      rw [read_order input addresses room range i]
      exact addresses[i].isLt⟩

/-- Recover the ordered typed indices from the retained tape. -/
def tape (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n) : List (Fin m) :=
  let packed := saveOrder input addresses room range
  tapeWith input addresses room range packed rfl

theorem tape_eq (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n) :
    tape input addresses room range = addresses.toList := by
  apply List.ext_getElem
  · simp [tape,tapeWith]
  · intro j hj ht
    simp only [tape,tapeWith,List.getElem_map,List.getElem_finRange]
    apply Fin.ext
    let i : Fin addresses.size := ⟨j,by simpa using ht⟩
    exact read_order input addresses room range i

private theorem tapeWith_eq (room : input.live+addresses.size ≤ capacity n) (range : m ≤ capacity n)
    (packed : State n) (same : packed = saveOrder input addresses room range) :
    tapeWith input addresses room range packed same = addresses.toList := by
  subst packed
  exact tape_eq input addresses room range

private def readFrozenEntry (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (packed : State n)
    (retained : (save state entries room fits).live ≤ packed.live) (i : Fin entries.size) : Entry :=
  let word := frozenField state entries room fits packed retained i
  ((word 0).val,unpackMask (word 1).val (word 2).val)

private theorem readFrozenEntry_eq (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (addresses : Array (Fin entries.size))
    (extra : (save state entries room fits).live+addresses.size ≤ capacity n) (range : entries.size ≤ capacity n)
    (packed : State n) (same : packed = saveOrder (save state entries room fits) addresses extra range)
    (retained : (save state entries room fits).live ≤ packed.live) (i : Fin entries.size) :
    readFrozenEntry state entries room fits packed retained i = readEntry state entries room fits i := by
  subst packed
  have field (j : Fin 3) : frozenField state entries room fits
      (saveOrder (save state entries room fits) addresses extra range) retained i j = readWord state entries room fits i j :=
    (save state entries room fits).read_old extra (fun k : Fin addresses.size => indexWord range addresses[k]) _
  simp only [readFrozenEntry,readEntry,field]

/-- The ordered output is decoded from one arena holding the record fields
and sorted tape simultaneously. Its key and mask order is the original
stable sort order, including ties. -/
def sortedEntries (fits : ∀ i : Fin entries.size, RowFits n entries[i])
    (room : state.live+entries.size*3+entries.size ≤ capacity n) : List Entry :=
  have main : state.live+entries.size*3 ≤ capacity n := by omega
  let records := save state entries main fits
  let scratch := orderWith state entries main fits records le_rfl
  let addresses := (ConcreteAllocatorRAM.materialize scratch.1).1
  have extra : records.live+addresses.size ≤ capacity n := by
    change state.live+entries.size*3+addresses.size ≤ capacity n
    change state.live+entries.size*3+(ConcreteAllocatorRAM.materialize (order state entries main fits).1).1.size ≤ capacity n
    simpa only [ConcreteAllocatorRAM.materialize_eq,List.size_toArray,order_length] using room
  have range : entries.size ≤ capacity n := by omega
  let packed := saveOrder records addresses extra range
  have retained : records.live ≤ packed.live := Nat.le_add_right ..
  (tapeWith records addresses extra range packed rfl).map (readFrozenEntry state entries main fits packed retained)

theorem sortedEntries_eq (fits : ∀ i : Fin entries.size, RowFits n entries[i])
    (room : state.live+entries.size*3+entries.size ≤ capacity n) :
    sortedEntries state entries fits room = (SortCost.sortWithCost byKey entries.toList).1 := by
  dsimp only [sortedEntries]
  rw [tapeWith_eq]
  trans (ConcreteAllocatorRAM.materialize (order state entries (by omega) fits).1).1.toList.map
    (readEntry state entries (by omega) fits)
  · apply congrArg (List.map · _)
      (show readFrozenEntry state entries (by omega) fits _ _ =
          readEntry state entries (by omega) fits from funext fun i =>
        readFrozenEntry_eq state entries _ fits _ _ _ _ rfl _ i)
  · rw [ConcreteAllocatorRAM.materialize_eq,List.toList_toArray]
    exact order_value state entries _ fits

/-- Copy the original decorated list to its ordinary, fixed-size array
before packing the retained arena records. Source and destination may
remain live together until the ordered scan returns. -/
def sortedList (xs : List Entry)
    (fits : ∀ i : Fin xs.toArray.size, RowFits n xs.toArray[i])
    (room : state.live+xs.toArray.size*3+xs.toArray.size ≤ capacity n) : List Entry :=
  let copy := ConcreteAllocatorRAM.materialize xs
  have same : copy.1 = xs.toArray := ConcreteAllocatorRAM.materialize_eq xs
  sortedEntries state copy.1
    (@Eq.ndrec _ xs.toArray (fun a => ∀ i : Fin a.size, RowFits n a[i]) fits copy.1 same.symm)
    (by rw [same]; exact room)

theorem sortedList_eq (xs : List Entry)
    (fits : ∀ i : Fin xs.toArray.size, RowFits n xs.toArray[i])
    (room : state.live+xs.toArray.size*3+xs.toArray.size ≤ capacity n) :
    sortedList state xs fits room = (SortCost.sortWithCost byKey xs).1 := by
  simp only [sortedList,sortedEntries_eq,ConcreteAllocatorRAM.materialize_eq]

/-- Each merge comparison requires at most two key reads. The stable
index sort keeps the original linear-times-depth work bound. -/
theorem sort_key_reads (room : state.live+entries.size*3 ≤ capacity n)
    (fits : ∀ i : Fin entries.size, RowFits n entries[i]) (depth : ℕ) (fitsDepth : entries.size ≤ 2^depth) :
    2*(order state entries room fits).2 ≤ 10*depth*entries.size := by
  have work := SortCost.sort_work_height
    (fun i j => decide (readKey state entries room fits i ≤ readKey state entries room fits j)) depth
    (List.finRange entries.size) (by simpa using fitsDepth)
  simp only [List.length_finRange] at work
  have placed : (order state entries room fits).2 ≤ 5*depth*entries.size := by
    simp only [order,orderWith_eq]
    exact work
  calc
    _ ≤ 2*(5*depth*entries.size) := Nat.mul_le_mul_left 2 placed
    _ = _ := by ring

/-- The selected weights and actual candidate lengths suffice to encode the
sort records, even with repeated keys or empty candidates. -/
theorem decorated_width (n : ℕ) (ws : List ℕ) (xs : List Mask)
    (bits : ws.sum.size ≤ IntegerRunResources.maxLen n)
    (lengths : ∀ x∈xs, x.length ≤ IntegerRunResources.maxLen n) :
    ∀ i : Fin (decorate ws xs).1.toArray.size, RowFits n (decorate ws xs).1.toArray[i] := by
  intro i
  have entry_mem : (decorate ws xs).1.toArray[i] ∈ (decorate ws xs).1 := by
    change (decorate ws xs).1[i.val] ∈ (decorate ws xs).1
    exact List.getElem_mem _
  let field := (decorate ws xs).1.toArray[i]
  change field ∈ (decorate ws xs).1 at entry_mem
  change RowFits n field
  rw [decorate_value] at entry_mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp entry_mem
  rw [←eq]
  have width : IntegerRunResources.maxLen n ≤ wordBits n := by
    unfold IntegerRunResources.maxLen wordBits
    omega
  have keyFits : ws.sum < 2^wordBits n :=
    (Nat.lt_size_self ws.sum).trans_le (Nat.pow_le_pow_right (by decide) (bits.trans width))
  refine ⟨⟨by simp [entry,pivotKey],?_⟩,(lengths x hx).trans width⟩
  exact (PESSProof.Integer.selectedSum_le ws x).trans_lt keyFits

/-- The original dense layout allocates three cells per decorated entry
and at least two cells per candidate mask. Four retained words per packed
record and ordered address therefore fit in that allowance. -/
theorem retained_words (ws : List ℕ) (xs : List Mask) :
    4*(decorate ws xs).1.length ≤ (xs.map (fun x => x.length+2)).sum+3*(decorate ws xs).1.length := by
  have masks : 2*xs.length ≤ (xs.map (fun x => x.length+2)).sum := by
    induction xs with
    | nil => simp
    | cons h t ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  simp only [decorate_value,List.length_map]
  omega

/-- The arena-backed ordered records give the exact stable terminal check
on the original masked candidate list. -/
theorem terminal_value (ws : List ℕ) (xs : List Mask)
    (room : state.live+((decorate ws xs).1.toArray).size*3+(decorate ws xs).1.toArray.size ≤ capacity n)
    (fits : ∀ i : Fin ((decorate ws xs).1.toArray).size, RowFits n ((decorate ws xs).1.toArray)[i]) :
    (checkAdjacent (sortedEntries state (decorate ws xs).1.toArray fits room)).1 = (terminal ws xs).1 := by
  rw [sortedEntries_eq]
  simp [terminal]

end
end PESS.ConcreteAllocatorSort
