import Analysis.ConcreteAllocatorCorrectionRead
import Analysis.ConcreteAllocatorPrimaryMemory
import Analysis.ConcreteAllocatorTrie
import Historical.IntegerMeasuredScan

/-! Measured recovery uses one arena-backed correction table for all ranks
of all lifted targets. The original primary rows and final compare/scan are
shared with the previously checked recovery algorithm. -/
namespace PESS.ConcreteAllocatorMeasuredRecovery
open IntegerWordArena ConcreteAllocator ConcreteAllocatorDPBuild IntegerRunResources
open CountingEncoding CountingDigits CorrectionRank CorrectionAccess PivotAccess
open IntegerHeadlineLifts IntegerHeadlineRecovery IntegerMeasuredScan

noncomputable section

variable (ws os : List ℕ) (p d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
variable {t : ℕ} (tape : Fin t → Fin p)

/-- The measured recovery's original primary rows, without eagerly
building a separate copy of the correction table. -/
def primaryRows : Array (Fin p × Row) :=
  let pivots := (ConcreteAllocatorPrimaryMemory.pivotBins ws p).1
  Array.ofFn fun i => (tape i, (prepareRow ws 1 (enumerate (pivots (tape i)) (pivotCap ws.length d w))).1)

theorem primary_eq :
    primaryRows ws p d w tape = (IntegerRunResources.build ws os p 1 d w tape).rows := by
  simp only [primaryRows,IntegerRunResources.build,ConcreteAllocatorPrimaryMemory.pivotBins_eq]

private abbrev ds := CorrectionAccess.digits ws os p

private def query {n : ℕ} {state : ConcreteAllocator.State n}
    (primary : Array (Fin p × Row)) (built : Built state terminal (boxSteps (ds ws os p)))
    (cap : ℕ) (a : IntegerMeasuredScan.Address t) : Option MaskPair :=
  match primary[a.2.1.val]? with
  | none => none
  | some row =>
    (ConcreteAllocatorCorrectionRead.readMeasured built
      ((target ws d (a.1-row.1.val) : ℤ) : ZMod (modulus ws p))
      ws os row.2.primary cap a.2.2 a.1).1

private theorem query_original {n : ℕ} {state : ConcreteAllocator.State n}
    (built : Built state terminal (boxSteps (ds ws os p))) (cap : ℕ) (a : IntegerMeasuredScan.Address t) :
    query ws os p d (primaryRows ws p d w tape) built cap a =
      PivotAccess.read (PivotAccess.build ws os p d w tape) ws os cap a.1 a.2.1.val a.2.2 := by
  rw [←one_value ws os p d w tape cap a]
  change _ = (addressRead (IntegerRunResources.build ws os p 1 d w tape) ws os
    (boxSteps (ds ws os p)) cap a).1
  simp only [query, primary_eq (os:=os), addressRead]
  cases (IntegerRunResources.build ws os p 1 d w tape).rows[a.2.1.val]? with
  | none => rfl
  | some row =>
    exact ConcreteAllocatorCorrectionRead.measured_value built _ ws os row.2.primary cap a.2.2 a.1

/-- Early collisions do not build a correction table. Otherwise one built
arena region is held live and reused for all measured address queries. -/
def recover {n : ℕ} (state : ConcreteAllocator.State n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds ws os p) ≤ capacity n)
    (width : bitLength (ds ws os p)+1 ≤ wordBits n) (cap limit q r : ℕ) :=
  let primary := primaryRows ws p d w tape
  match primary.toList.findSome? (fun row => row.2.early) with
  | some z => some (liftEarly os z)
  | none =>
    let built := build state terminal (boxSteps (ds ws os p))
      (by simpa only [ConcreteAllocatorCounters.cells_eq,boxSteps_length] using room)
      (by simpa only [boxSteps_length] using width)
    (scan ((visits (lifts q r limit) t cap).filterMap (query ws os p d primary built cap))).1

/-- Recover exactly the same original mask pair as the existing measured
algorithm on the same labels, ranks and all lifted targets. -/
theorem recover_eq {n : ℕ} (state : ConcreteAllocator.State n)
    (room : state.live+ConcreteAllocatorCounters.cells (ds ws os p) ≤ capacity n)
    (width : bitLength (ds ws os p)+1 ≤ wordBits n) (cap limit q r : ℕ) :
    recover ws os p d w tape state room width cap limit q r =
      IntegerMeasuredScan.recover ws os p d w tape cap limit q r := by
  rw [IntegerMeasuredScan.recover_eq,findPair_exact]
  have early_eq : (primaryRows ws p d w tape).toList.findSome? (fun row => row.2.early) =
      PivotAccess.early (PivotAccess.build ws os p d w tape) :=
    by simpa only [primary_eq (os:=os),IntegerRunResources.early] using IntegerRunResources.early_eq ws os p 1 d w tape
  simp only [recover,early_eq]
  cases PivotAccess.early (PivotAccess.build ws os p d w tape) with
  | some _ => rfl
  | none =>
    simp only [query_original,visits,candidates,List.filterMap_flatMap,List.filterMap_map,Function.comp_def]
    congr 2
    apply congrArg (fun f => (lifts q r limit).flatMap f)
    funext target
    have vals : (List.finRange t).map Fin.val = List.range t := by
      apply List.ext_getElem <;> simp
    rw [← vals,List.flatMap_map]

open ConcreteAllocatorTrie ConcreteAllocatorCorrectionRead

/-- The measured ticket selects these pivot rows before visiting any ranks. -/
def bankRows : List Row := (primaryRows ws p d w tape).toList.map Prod.snd

omit [NeZero (modulus ws p)] in
theorem bankRows_length : (bankRows ws p d w tape).length = t := by
  simp [bankRows,primaryRows]

private def cachedDigits (primary : ℤ → Option Mask) (v : ℤ) (xs : List ℕ) : Option MaskPair × ℕ :=
  let z := (unpackCost ws.length xs).1
  let target := v-((signedKey ws z.1).1+(IntegerHeadlinePrimary.sumKey os z.2).1)
  let restored := (primary target).bind (fun x => (reconstruct z x).1)
  (restored.bind (fun x => (validateCost ws os 0 v x).1),0)

private theorem cachedDigits_value (primary : ℤ → Option Mask) (old : IntegerHeadlinePrimary.Prepared)
    (same : ∀ v, primary v = (IntegerHeadlinePrimary.lookup old v).1) (v : ℤ) (xs : List ℕ) :
    (cachedDigits ws os primary v xs).1 = (IntegerMeasuredRead.digits ws os old v xs).1 := by
  simp only [cachedDigits,IntegerMeasuredRead.digits,IntegerMeasuredRead.exactHit,next_value,same]

private def queryBank {n : ℕ} {state : ConcreteAllocator.State n}
    (trieState : ConcreteAllocator.State n) (cache : Array CachedRow)
    (built : Built state terminal (boxSteps (ds ws os p))) (cap : ℕ)
    (a : IntegerMeasuredScan.Address t) : Option MaskPair :=
  cache[a.2.1.val]?.bind fun row =>
    (readWith built ((target ws d (a.1-(tape a.2.1).val) : ℤ) : ZMod (modulus ws p)) cap a.2.2
      (cachedDigits ws os (primaryCached trieState row) a.1)).1

abbrev BankSetup (n : ℕ) :=
  ∀ row∈bankRows ws p d w tape, (∀ u ∈ pack row.primary.t, u < 2^wordBits n) ∧
    (∀ u ∈ pack row.secondary, u < 2^wordBits n)

private theorem queryBank_eq {n : ℕ} {state : ConcreteAllocator.State n}
    (bankRoom : state.live+bankWords (bankRows ws p d w tape) ≤ capacity n)
    (tables : BankSetup ws p d w tape n)
    (built : Built (prepareBank state (bankRows ws p d w tape) bankRoom tables).1 terminal (boxSteps (ds ws os p)))
    (cap : ℕ) (a : IntegerMeasuredScan.Address t) :
    let bank := prepareBank state (bankRows ws p d w tape) bankRoom tables
    queryBank ws os p d tape built.state bank.2 built cap a = query ws os p d (primaryRows ws p d w tape) built cap a := by
  let bank := prepareBank state (bankRows ws p d w tape) bankRoom tables
  let row : Row := (prepareRow ws 1 (enumerate (pivotBins ws p (tape a.2.1)) (pivotCap ws.length d w))).1
  have atRows : a.2.1.val < (primaryRows ws p d w tape).size := by simp [primaryRows]
  have cached : a.2.1.val < bank.2.size := by
    simp only [bank,prepareBank,List.size_toArray,describe_length,bankRows_length]
    exact a.2.1.isLt
  let i : Fin (bankRows ws p d w tape).length := ⟨a.2.1.val,by simpa only [bankRows_length] using a.2.1.isLt⟩
  have getRow : (bankRows ws p d w tape).get i = row := by
    simp [bankRows,primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,i,row]
  have getLabel : (primaryRows ws p d w tape)[a.2.1.val] = (tape a.2.1,row) := by
    simp [primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,row]
  have keep : (prepareBank state (bankRows ws p d w tape) bankRoom tables).1.live ≤ built.state.live := by
    rw [built.live]
    exact Nat.le_add_right ..
  have preserves : Retains bank.1 built.state := ⟨keep,built.stable⟩
  have agrees (v : ℤ) : primaryCached built.state bank.2[a.2.1.val] v =
      (IntegerHeadlinePrimary.lookup row.primary v).1 := by
    rw [←getRow]
    exact cached_primary_after state built.state (bankRows ws p d w tape) bankRoom tables preserves i v
  change queryBank ws os p d tape built.state bank.2 built cap a = _
  simp only [queryBank,query,Array.getElem?_eq_getElem cached, Array.getElem?_eq_getElem atRows,
    getLabel,Option.bind_some]
  rw [readWith_value,readMeasured,readWith_value]
  split_ifs with ok
  · simp only [next_value,cachedDigits_value _ _ _ _ agrees]
  · rfl

/-- On a reached measured recovery, prepare one trie bank and one correction
counter rectangle, then reuse both for all ranks and all lifted targets. -/
def recoverBank {n : ℕ} (state : ConcreteAllocator.State n)
    (room : state.live+bankWords (bankRows ws p d w tape)+ConcreteAllocatorCounters.cells (ds ws os p) ≤ capacity n)
    (tables : BankSetup ws p d w tape n)
    (width : bitLength (ds ws os p)+1 ≤ wordBits n) (cap limit q r : ℕ) : Option (MaskPair × MaskPair) :=
  let primary := (primaryRows ws p d w tape).toList
  match primary.findSome? (fun row => row.2.early) with
  | some z => some (liftEarly os z)
  | none =>
    have bankRoom : state.live+bankWords (bankRows ws p d w tape) ≤ capacity n := (Nat.le_add_right ..).trans room
    let rows := primary.map Prod.snd
    let bank := prepareBank state rows bankRoom tables
    have slots : bank.1.live = state.live+bankWords (bankRows ws p d w tape) :=
      (bank_footprint state (bankRows ws p d w tape) bankRoom tables).1
    let built := build bank.1 terminal (boxSteps (ds ws os p))
      (by rw [slots,boxSteps_length,←ConcreteAllocatorCounters.cells_eq]; exact room)
      (by simpa only [boxSteps_length] using width)
    (scan ((visits (lifts q r limit) t cap).filterMap (queryBank ws os p d tape built.state bank.2 built cap))).1

/-- Full result equality on the selected measured labels and residue. -/
theorem recoverBank_eq {n : ℕ} (state : ConcreteAllocator.State n)
    (room : state.live+bankWords (bankRows ws p d w tape)+ConcreteAllocatorCounters.cells (ds ws os p) ≤ capacity n)
    (tables : BankSetup ws p d w tape n)
    (width : bitLength (ds ws os p)+1 ≤ wordBits n) (cap limit q r : ℕ) :
    recoverBank ws os p d w tape state room tables width cap limit q r =
      IntegerMeasuredScan.recover ws os p d w tape cap limit q r := by
  rw [IntegerMeasuredScan.recover_eq,findPair_exact]
  have early_eq : (primaryRows ws p d w tape).toList.findSome? (fun row => row.2.early) =
      PivotAccess.early (PivotAccess.build ws os p d w tape) :=
    by simpa only [primary_eq (os:=os),IntegerRunResources.early] using IntegerRunResources.early_eq ws os p 1 d w tape
  simp only [recoverBank,early_eq]
  cases PivotAccess.early (PivotAccess.build ws os p d w tape) with
  | some _ => rfl
  | none =>
    simp only [visits,candidates,List.filterMap_flatMap,List.filterMap_map,Function.comp_def]
    congr 2
    apply congrArg (fun f => (lifts q r limit).flatMap f)
    funext target
    have vals : (List.finRange t).map Fin.val = List.range t := by
      apply List.ext_getElem <;> simp
    rw [← vals,List.flatMap_map]
    apply congrArg (fun f => (List.finRange t).flatMap f)
    funext a
    apply congrArg (fun f => (List.range cap).filterMap f)
    funext j
    have bankRoom : state.live+bankWords (bankRows ws p d w tape) ≤ capacity n := (Nat.le_add_right ..).trans room
    let bank := prepareBank state (bankRows ws p d w tape) bankRoom tables
    have slots : bank.1.live = state.live+bankWords (bankRows ws p d w tape) :=
      (bank_footprint state (bankRows ws p d w tape) bankRoom tables).1
    let built := build bank.1 terminal (boxSteps (ds ws os p))
      (by rw [slots,boxSteps_length,←ConcreteAllocatorCounters.cells_eq]; exact room)
      (by simpa only [boxSteps_length] using width)
    exact (queryBank_eq ws os p d w tape bankRoom tables built cap (target,a,j)).trans
      (query_original ws os p d w tape built cap (target,a,j))

end
end PESS.ConcreteAllocatorMeasuredRecovery
