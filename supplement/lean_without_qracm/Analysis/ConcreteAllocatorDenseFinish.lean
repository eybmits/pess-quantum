import Analysis.ConcreteAllocatorCorrectionRead
import Analysis.ConcreteAllocatorPrimaryMemory
import Analysis.ConcreteAllocatorTapeSort
import Analysis.ConcreteAllocatorTrie
import Historical.IntegerRunResourcesTrace

/-! Dense terminal's complete address scan with one arena-backed correction
table. The ordinary primary dictionary and terminal checks are shared. -/
namespace PESS.ConcreteAllocatorDenseFinish
open IntegerWordArena ConcreteAllocator ConcreteAllocatorDPBuild IntegerRunResources
open CountingEncoding CountingDigits CorrectionRank CorrectionAccess PivotAccess
open IntegerHeadlineLifts IntegerHeadlinePrimary PaperBirthday ResidueFamily
set_option maxHeartbeats 130000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os) {k : ℕ} (history : C.flatPlan.History k)

private abbrev settings : C.Settings := history.1.1
private abbrev prime := (settings C history).1.1.val
private abbrev ds := CorrectionAccess.digits ws os (prime C history)

private def primaryRows [NeZero (modulus [] (prime C history))] : Array (Fin (prime C history) × Row) :=
  let z := settings C history
  let p := prime C history
  let cap := pivotCap ws.length C.d C.w
  let pivots := (ConcreteAllocatorPrimaryMemory.pivotBins ws p).1
  Array.ofFn fun i => (z.1.2 i, (prepareRow ws z.2.val (enumerate (pivots (z.1.2 i)) cap)).1)

variable [NeZero (modulus ws (prime C history))] [NeZero (modulus [] (prime C history))]

private def original :=
  let z := settings C history
  IntegerRunResources.build ws os (prime C history) z.2.val C.d C.w z.1.2

private theorem primary_eq : primaryRows C history = (original C history).rows := by
  simp only [primaryRows,original,IntegerRunResources.build,ConcreteAllocatorPrimaryMemory.pivotBins_eq]

private def query {n : ℕ} {state : ConcreteAllocator.State n}
    (primary : Array (Fin (prime C history) × Row))
    (built : Built state terminal (boxSteps (ds C history))) (a : Fin C.addressSize) : Option Mask :=
  let z := settings C history
  let v := history.1.2.val
  let pos := C.coordinates.symm a
  (primary[pos.1.1.val]?.bind fun row =>
    (ConcreteAllocatorCorrectionRead.read built
      ((target ws C.d ((v : ℤ)-row.1.val) : ℤ) : ZMod (modulus ws (prime C history)))
      ws os row.2 C.corrections pos.1.2.val z.2.val C.T pos.2.val
      (z.1.1.val*z.2.val) v).1).map merge

private def oldQuery (a : Fin C.addressSize) : Option Mask :=
  let z := settings C history
  let v := history.1.2.val
  let pos := C.coordinates.symm a
  let F := original C history
  (F.rows[pos.1.1.val]?.bind fun row =>
    (readWithCost ws os row.2 (F.correction ((v : ℤ)-row.1.val))
      (boxSteps (ds C history)) C.corrections pos.1.2.val z.2.val C.T pos.2.val
      (z.1.1.val*z.2.val) v).1).map merge

private theorem query_original {n : ℕ} {state : ConcreteAllocator.State n}
    (built : Built state terminal (boxSteps (ds C history))) :
    query C history (primaryRows C history) built = oldQuery C history := by
  funext a
  simp only [query,oldQuery,primary_eq]
  congr 1
  apply congrArg (fun f => ((original C history).rows[(C.coordinates.symm a).1.1.val]?).bind f)
  funext row
  exact ConcreteAllocatorCorrectionRead.read_value built _ _ _ _ _ _ _ _ _ _ _

/-- An early collision needs no correction table. Otherwise construct one
in the arena and reuse it across both observed address tapes. -/
def finish {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history) ≤ capacity n)
    (width : bitLength (ds C history)+1 ≤ wordBits n) : Option (IntegerDenseRun.Pair whole.length) :=
  let primary := primaryRows C history
  let found := (primary.toList.findSome? (fun row => row.2.early)).map (liftEarly os)
  let pair := found.map (fun ab => (merge ab.1,merge ab.2))
  let candidates := match pair with
    | some xy => (some xy,1)
    | none =>
      let built := build state terminal (boxSteps (ds C history))
        (by simpa only [ConcreteAllocatorCounters.cells_eq,boxSteps_length] using room)
        (by simpa only [boxSteps_length] using width)
      terminal whole (decodedTapes (query C history primary built) history.2)
  (next candidates (finalCheck whole)).1

/-- The arena-backed scan returns the same dense terminal result on the
same measured addresses and selected tables. -/
theorem finish_eq {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history) ≤ capacity n)
    (width : bitLength (ds C history)+1 ≤ wordBits n) :
    finish C history whole state room width = (ordinaryFinish whole C history).1 := by
  let condition := ((early (original C history)).map (liftEarly os)).map
    (fun ab => (merge ab.1,merge ab.2))
  let compiled := build state terminal (boxSteps (ds C history))
    (by simpa only [ConcreteAllocatorCounters.cells_eq,boxSteps_length] using room)
    (by simpa only [boxSteps_length] using width)
  unfold finish
  rw [primary_eq]
  change (next (match condition with
    | some xy => (some xy,1)
    | none => IntegerRunResources.terminal whole
        (decodedTapes (query C history (original C history).rows compiled) history.2))
      (finalCheck whole)).1 =
    (next (match condition with
      | some xy => (some xy,1)
      | none => IntegerRunResources.terminal whole (decodedTapes (oldQuery C history) history.2))
        (finalCheck whole)).1
  have equal : query C history (original C history).rows compiled = oldQuery C history := by
    simpa only [primary_eq] using query_original C history compiled
  rw [equal]

abbrev ordinaryCandidates := decodedTapes (C.flatPlan.decode history.1.1 history.1.2) history.2

private theorem oldQuery_decode : oldQuery C history = C.flatPlan.decode history.1.1 history.1.2 := by
  funext a
  let z := settings C history
  let v := history.1.2
  change _ = (C.decode z v a).map merge
  rw [←measured_eq C z v a]
  simp only [oldQuery,measured]
  rw [show IntegerRunResources.build ws os z.1.1.val z.2.val C.d C.w z.1.2 = original C history from rfl]
  cases (original C history).rows[(C.coordinates.symm a).1.1.val]? <;> rfl

omit [NeZero (modulus ws (prime C history))] [NeZero (modulus [] (prime C history))] in
private theorem candidate_length (x : Mask) (hx : x ∈ ordinaryCandidates C history) :
    x.length = ws.length+os.length := by
  obtain ⟨a,_,hit⟩ := List.mem_filterMap.mp hx
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨lw,lo⟩ := C.decode_sound _ _ _ hy
  simp [merge,lw,lo]

private def scanPacked {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history)+4*(decorate whole (ordinaryCandidates C history)).1.length
      ≤ capacity n) (width : bitLength (ds C history)+1 ≤ wordBits n) : Option (Mask × Mask) := by
  have correctionRoom : state.live+ConcreteAllocatorCounters.cells (ds C history) ≤ capacity n := (Nat.le_add_right ..).trans room
  let compiled := build state terminal (boxSteps (ds C history))
    (by simpa only [ConcreteAllocatorCounters.cells_eq,boxSteps_length] using correctionRoom)
    (by simpa only [boxSteps_length] using width)
  let candidates := decodedTapes (query C history (primaryRows C history) compiled) history.2
  have known : candidates = ordinaryCandidates C history := by
    simp only [candidates,query_original,oldQuery_decode,ordinaryCandidates]
    rfl
  have cap : compiled.state.live+(decorate whole candidates).1.toArray.size*3+
      (decorate whole candidates).1.toArray.size ≤ capacity n := by
    rw [compiled.live, List.size_toArray, known, boxSteps_length, ←ConcreteAllocatorCounters.cells_eq]
    simpa only [List.size_toArray] using show state.live+ConcreteAllocatorCounters.cells (ds C history)+
      (decorate whole (ordinaryCandidates C history)).1.length*3+(decorate whole (ordinaryCandidates C history)).1.length ≤
      capacity n from by omega
  have words : ∀ i : Fin (decorate whole candidates).1.toArray.size,
      ConcreteAllocatorSort.RowFits n (decorate whole candidates).1.toArray[i] := by
    apply ConcreteAllocatorSort.decorated_width n whole candidates bits
    intro x hx
    rw [known] at hx
    rw [candidate_length C history x hx,←List.length_append,joined]
    exact length
  exact (checkAdjacent (ConcreteAllocatorSort.sortedList compiled.state
    (decorate whole candidates).1 words cap)).1

private theorem scanPacked_eq {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history)+4*(decorate whole (ordinaryCandidates C history)).1.length
      ≤ capacity n) (width : bitLength (ds C history)+1 ≤ wordBits n) :
    scanPacked C history whole state joined length bits room width =
      (IntegerRunResources.terminal whole (ordinaryCandidates C history)).1 := by
  simp only [scanPacked,ConcreteAllocatorSort.sortedList_eq,query_original,oldQuery_decode,
    IntegerRunResources.terminal]
  rfl

/-- The selected correction counters stay live during the packed stable
sort. An early collision skips the correction table and sort entirely. -/
def finishPacked {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history)+4*(decorate whole (ordinaryCandidates C history)).1.length
      ≤ capacity n) (width : bitLength (ds C history)+1 ≤ wordBits n) : Option (IntegerDenseRun.Pair whole.length) :=
  let found := ((primaryRows C history).toList.findSome? (fun row => row.2.early)).map (liftEarly os)
  let pair := found.map (fun ab => (merge ab.1,merge ab.2))
  let candidates := match pair with
    | some xy => some xy
    | none => scanPacked C history whole state joined length bits room width
  candidates.bind (fun xy => (finalCheck whole xy).1)

theorem finishPacked_eq {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds C history)+4*(decorate whole (ordinaryCandidates C history)).1.length
      ≤ capacity n) (width : bitLength (ds C history)+1 ≤ wordBits n) :
    finishPacked C history whole state joined length bits room width = (ordinaryFinish whole C history).1 := by
  let condition := ((early (original C history)).map (liftEarly os)).map (fun ab => (merge ab.1,merge ab.2))
  have lookup : oldQuery C history = C.flatPlan.decode history.1.1 history.1.2 := oldQuery_decode C history
  have ordinary : (ordinaryFinish whole C history).1 =
      (next (match condition with
        | some xy => (some xy,1)
        | none => IntegerRunResources.terminal whole (ordinaryCandidates C history)) (finalCheck whole)).1 := by
    change (next (match condition with
      | some xy => (some xy,1)
      | none => IntegerRunResources.terminal whole (decodedTapes (oldQuery C history) history.2))
      (finalCheck whole)).1 = _
    rw [lookup]
    rfl
  unfold finishPacked
  rw [primary_eq,ordinary,next_value]
  change (match condition with | some xy => some xy | none => scanPacked C history whole state joined length bits room width).bind _ = _
  rw [scanPacked_eq]
  cases condition <;> rfl

open ConcreteAllocatorTrie ConcreteAllocatorCorrectionRead

/-- The selected dense terminal's row order follows the original labels. -/
def bankRows : List Row := (primaryRows C history).toList.map Prod.snd

omit [NeZero (modulus ws (prime C history))] in
theorem bankRows_length : (bankRows C history).length = C.labels := by simp [bankRows,primaryRows]

theorem bankRows_spec : bankRows C history =
    (IntegerRunResources.build ws os (prime C history) (settings C history).2.val C.d C.w
      (settings C history).1.2).rows.toList.map Prod.snd :=
  congrArg (fun rows => rows.toList.map Prod.snd) (primary_eq C history)

omit [NeZero (modulus ws (prime C history))] in
theorem bankRows_ofFn : bankRows C history = List.ofFn (fun i : Fin C.labels =>
    (prepareRow ws (settings C history).2.val
      (enumerate (pivotBins ws (prime C history) ((settings C history).1.2 i)) (pivotCap ws.length C.d C.w))).1) := by
  simp [bankRows,primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,Array.toList_ofFn,List.map_ofFn,Function.comp_def]

abbrev BankSetup (n : ℕ) := ∀ row∈bankRows C history,
  (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧ (∀ u ∈ pack row.secondary, u < 2^wordBits n)

private def cachedDigits (lookup : ℤ → Option Mask) (Q : ℕ) (v : ℤ) (xs : List ℕ) : Option MaskPair × ℕ :=
  let z := (unpackCost ws.length xs).1
  let target := v-((signedKey ws z.1).1+(sumKey os z.2).1)
  let restored := (lookup target).bind (fun x => (reconstruct z x).1)
  (restored.bind (fun x => (validateCost ws os Q v x).1),0)

private theorem cachedDigits_value (lookup : ℤ → Option Mask) (old : Row) (r T rank Q : ℕ)
    (same : ∀ v, lookup v = (lookupBoth old.primary old.secondary r T rank v).1) (v : ℤ) (xs : List ℕ) :
    (cachedDigits (ws:=ws) (os:=os) lookup Q v xs).1 = (readDigits ws os old r T rank Q v xs).1 := by
  simp only [cachedDigits,readDigits,hitCost,next_value,same]

private def queryBank {n : ℕ} {state : ConcreteAllocator.State n}
    (cache : Array CachedRow) (built : Built state terminal (boxSteps (ds C history)))
    (a : Fin C.addressSize) : Option Mask :=
  let z := settings C history
  let pos := C.coordinates.symm a
  let v := history.1.2.val
  let label := z.1.2 pos.1.1
  (cache[pos.1.1.val]?.bind fun row =>
    (readWith built ((target ws C.d ((v : ℤ)-label.val) : ℤ) : ZMod (modulus ws (prime C history)))
      C.corrections pos.1.2.val (cachedDigits (ws:=ws) (os:=os)
        (rowCached built.state row z.2.val C.T pos.2.val) (z.1.1.val*z.2.val) v)).1).map merge

private theorem queryBank_eq {n : ℕ} {state : ConcreteAllocator.State n}
    (bankRoom : state.live+bankWords (bankRows C history) ≤ capacity n) (tables : BankSetup C history n)
    (built : Built (prepareBank state (bankRows C history) bankRoom tables).1 terminal (boxSteps (ds C history))) :
    let bank := prepareBank state (bankRows C history) bankRoom tables
    queryBank C history bank.2 built = query C history (primaryRows C history) built := by
  funext a
  let bank := prepareBank state (bankRows C history) bankRoom tables
  let z := settings C history
  let p := prime C history
  let j := (C.coordinates.symm a).1.1
  let label := z.1.2 j
  let row : Row := (prepareRow ws z.2.val (enumerate (pivotBins ws p label) (pivotCap ws.length C.d C.w))).1
  let i : Fin (bankRows C history).length := ⟨j.val,by simpa only [bankRows_length] using j.isLt⟩
  have atRows : j.val < (primaryRows C history).size := by simp [primaryRows,j]
  have atCache : j.val < bank.2.size := by
    simp only [bank,prepareBank,List.size_toArray,describe_length,bankRows_length]
    exact j.isLt
  have getRow : (bankRows C history).get i = row := by simp [bankRows,primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,i,row,label,p,z,j]
  have getLabel : (primaryRows C history)[j.val] = (label,row) := by simp [primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,row,label,p,z,j]
  have keep : (prepareBank state (bankRows C history) bankRoom tables).1.live ≤ built.state.live := by
    rw [built.live]
    exact Nat.le_add_right ..
  have preserves : Retains bank.1 built.state := ⟨keep,built.stable⟩
  have agrees (v : ℤ) :
      rowCached built.state bank.2[j.val] z.2.val C.T (C.coordinates.symm a).2.val v =
        (lookupBoth row.primary row.secondary z.2.val C.T (C.coordinates.symm a).2.val v).1 := by
    rw [←getRow]
    exact cached_lookup_after state built.state (bankRows C history) bankRoom tables preserves i _ _ _ v
  change (queryBank C history bank.2 built a) = _
  simp only [queryBank,query]
  rw [show bank.2[(C.coordinates.symm a).1.1.val]? = some bank.2[j.val] from Array.getElem?_eq_getElem atCache,
    show (primaryRows C history)[(C.coordinates.symm a).1.1.val]? = some (label,row) from
      (Array.getElem?_eq_getElem atRows).trans (congrArg some getLabel)]
  simp only [Option.bind_some,ConcreteAllocatorCorrectionRead.read,readWith_value]
  split_ifs with ok
  · simp only [next_value]
    let b := select (ds C history) (rows (ds C history)).1
      ((target ws C.d ((history.1.2.val : ℤ)-label.val) : ℤ) : ZMod (modulus ws (prime C history)))
    let decoded := (decodeCost b (boxSteps (ds C history)) (C.coordinates.symm a).1.2.val).1
    apply congrArg (fun f => (decoded.bind f).map merge)
    funext xs
    exact cachedDigits_value _ row z.2.val C.T (C.coordinates.symm a).2.val _ agrees _ xs
  · rfl

private def scanBankPacked {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+bankWords (bankRows C history)+ConcreteAllocatorCounters.cells (ds C history)+
      4*(decorate whole (ordinaryCandidates C history)).1.length ≤ capacity n)
    (tables : BankSetup C history n) (width : bitLength (ds C history)+1 ≤ wordBits n)
    (rows : List Row) (sameRows : rows = bankRows C history) :
    {out : Option (Mask × Mask) // out = (IntegerRunResources.terminal whole (ordinaryCandidates C history)).1} := by
  have bankRoom : state.live+bankWords rows ≤ capacity n := by
    rw [sameRows]
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans room)
  have rowWidths : ∀ row∈rows, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
      (∀ u ∈ pack row.secondary, u < 2^wordBits n) := by
    simpa only [sameRows] using tables
  let bank := prepareBank state rows bankRoom rowWidths
  have slots : bank.1.live = state.live+bankWords (bankRows C history) :=
    (bank_footprint state rows bankRoom rowWidths).1.trans (by rw [sameRows])
  let built := build bank.1 terminal (boxSteps (ds C history))
    (by rw [slots,boxSteps_length,←ConcreteAllocatorCounters.cells_eq]; exact (Nat.le_add_right ..).trans room)
    (by simpa only [boxSteps_length] using width)
  let candidates := decodedTapes (queryBank C history bank.2 built) history.2
  have known : candidates = ordinaryCandidates C history := by
    have same : queryBank C history bank.2 built = query C history (primaryRows C history) built :=
      by
        subst rows
        exact queryBank_eq C history bankRoom tables built
    change decodedTapes (queryBank C history bank.2 built) history.2 = _
    rw [same,query_original,oldQuery_decode]
    rfl
  have cap : built.state.live+(decorate whole candidates).1.toArray.size*3+
      (decorate whole candidates).1.toArray.size ≤ capacity n := by
    rw [built.live, slots,List.size_toArray,known,boxSteps_length,←ConcreteAllocatorCounters.cells_eq]
    omega
  have words : ∀ i : Fin (decorate whole candidates).1.toArray.size,
      ConcreteAllocatorSort.RowFits n (decorate whole candidates).1.toArray[i] := by
    apply ConcreteAllocatorSort.decorated_width n whole candidates bits
    intro x hx
    rw [known] at hx
    rw [candidate_length C history x hx,←List.length_append,joined]
    exact length
  refine ⟨(checkAdjacent (ConcreteAllocatorSort.sortedList built.state
    (decorate whole candidates).1 words cap)).1,?_⟩
  rw [ConcreteAllocatorSort.sortedList_eq,known]
  rfl

private theorem scanBankPacked_eq {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+bankWords (bankRows C history)+ConcreteAllocatorCounters.cells (ds C history)+
      4*(decorate whole (ordinaryCandidates C history)).1.length ≤ capacity n)
    (tables : BankSetup C history n) (width : bitLength (ds C history)+1 ≤ wordBits n)
    (rows : List Row) (sameRows : rows = bankRows C history) :
    (scanBankPacked C history whole state joined length bits room tables width rows sameRows).val =
      (IntegerRunResources.terminal whole (ordinaryCandidates C history)).1 :=
  (scanBankPacked C history whole state joined length bits room tables width rows sameRows).property

/-- On the reached terminal, retain its trie bank and correction counters
through the packed stable sort, in one ordinary arena. -/
def finishBankPacked {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+bankWords (bankRows C history)+ConcreteAllocatorCounters.cells (ds C history)+
      4*(decorate whole (ordinaryCandidates C history)).1.length ≤ capacity n)
    (tables : BankSetup C history n) (width : bitLength (ds C history)+1 ≤ wordBits n)
    : Option (IntegerDenseRun.Pair whole.length) :=
  let primary := (primaryRows C history).toList
  let found := (primary.findSome? (fun row => row.2.early)).map (liftEarly os)
  let pair := found.map (fun ab => (merge ab.1,merge ab.2))
  let candidates := match pair with
    | some xy => some xy
    | none => (scanBankPacked C history whole state joined length bits room tables width
        (primary.map Prod.snd) rfl).val
  candidates.bind (fun xy => (finalCheck whole xy).1)

theorem finishBankPacked_eq {n : ℕ} (whole : List ℕ) (state : ConcreteAllocator.State n)
    (joined : ws++os=whole) (length : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (room : state.live+bankWords (bankRows C history)+ConcreteAllocatorCounters.cells (ds C history)+
      4*(decorate whole (ordinaryCandidates C history)).1.length ≤ capacity n)
    (tables : BankSetup C history n) (width : bitLength (ds C history)+1 ≤ wordBits n) :
    finishBankPacked C history whole state joined length bits room tables width = (ordinaryFinish whole C history).1 := by
  have onlySort : state.live+ConcreteAllocatorCounters.cells (ds C history)+
      4*(decorate whole (ordinaryCandidates C history)).1.length ≤ capacity n := by omega
  rw [←finishPacked_eq C history whole state joined length bits onlySort width]
  simp only [finishBankPacked,finishPacked,scanPacked_eq]
  rw [scanBankPacked_eq C history whole state joined length bits room tables width
    ((primaryRows C history).toList.map Prod.snd) rfl]

end
end PESS.ConcreteAllocatorDenseFinish
