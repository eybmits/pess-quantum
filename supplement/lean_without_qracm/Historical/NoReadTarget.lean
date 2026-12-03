import Historical.MarkerRead
import PESS.CompactMeasuredExecution

/-! Paired measured searches whose marker executes the ordinary native
substitutions. Literal table lookups used for classical validation are
charged as classical work. The quantum computation has no table-read gate.
The workspace charge conservatively provides the sum of all extra clean
read-register widths while the original wires stay allocated. -/
namespace PESS.PaperNoReadTarget

open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution
open CompactWordPredicateResources SearchExecution PaperMarkerRead TableWordQuantum TableWordProgram
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

def surcharge (B : ℕ) := 524288*B^3 + baseCost B*(104*B) + 12*recordCost B

theorem surcharge_mono {x y : ℕ} (h : x≤y) : surcharge x ≤ surcharge y := by
  unfold surcharge baseCost recordCost
  gcongr

noncomputable def scratch {w n r : ℕ} [NeZero w] : Instruction w n r → ℕ
  | .block ⟨_,_,.fixedRead t _⟩ => WordArithmeticQuantum.physicalBits
      (PaperNativeRead.compiledTable t).code w
  | _ => 0

private theorem scratch_op {w n r : ℕ} [NeZero w] (op : Instruction w n r) :
    scratch op ≤ baseCost w*op.tableReads + recordCost w*op.capturedRecords := by
  cases op with
  | copy _ => simp [scratch]
  | block b =>
    rcases b with ⟨_,_,b⟩
    cases b with
    | native => simp [scratch]
    | fixedRead t a =>
      change _ ≤ baseCost w * 1 + recordCost w * t.size
      rw [Nat.mul_one]; exact readBits_bound t

private theorem scratch_sum {w n r : ℕ} [NeZero w] (ops : List (Instruction w n r)) :
    (ops.map scratch).sum ≤ baseCost w*(ops.map Instruction.tableReads).sum+
      recordCost w*(ops.map Instruction.capturedRecords).sum := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    have hp := scratch_op op
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j,1≤d j)
variable (i : Fin m) (h : ℕ) (hh : 0<h) [Nonempty (Right d i h)]
variable (tab : SortedDictionary.Prepared (LowDigits d i h)) (tgt : ZMod q)

private abbrev source (ex : Option (Right d i h)) :=
  (CompactWordPredicate.code d a i h tab tgt (CompactWordSearch.excludedRanks d i h ex)).code

private noncomputable def extraScratch (ex : Option (Right d i h)) : ℕ :=
  ((TableWordQuantum.code (source d a i h tab tgt ex) (TableWordPhase.outputs
      (CompactHybridPhase.selected d a i h tab tgt ex))).map scratch).sum

private theorem costs_bound (ex : Option (Right d i h)) (ht : tab.data.size ≤ 1) :
    let p := source d a i h tab tgt ex
    let sel := CompactHybridPhase.selected d a i h tab tgt ex
    let B := querySize (q:=q) d i h tab
    phaseEvents p sel ≤ surcharge B ∧ extraScratch d a i h tab tgt ex ≤ surcharge B := by
  dsimp only
  let p := source d a i h tab tgt ex
  let sel := CompactHybridPhase.selected d a i h tab tgt ex
  let w := CompactWordWidth.width (q:=q) d i h tab.data.size
  let B := querySize (q:=q) d i h tab
  have hw : w ≤ B := by dsimp [w,B,querySize]; omega
  have hbase : baseCost w ≤ baseCost B := by unfold baseCost; gcongr
  have hrec : recordCost w ≤ recordCost B := by unfold recordCost; gcongr
  have hp := small_marker_events d a i h tab tgt ex ht
  constructor
  · apply hp.trans
    unfold surcharge
    gcongr
  have hs := scratch_sum (TableWordQuantum.code p (TableWordPhase.outputs sel))
  change extraScratch d a i h tab tgt ex ≤ baseCost w*TableWordQuantum.tableReads p _ +
    recordCost w*TableWordQuantum.retainedRecords p _ at hs
  rw [TableWordQuantum.retainedRecords_eq] at hs
  have hr := CompactHybridResources.tableReads_bound d a i h tab tgt ex
  change TableWordQuantum.tableReads p (TableWordPhase.outputs sel) +
    TableWordQuantum.tableReads p (TableWordPhase.outputs sel) ≤ 104*B at hr
  have hrc : p.capturedRecords ≤ 3 := by
    rw [show p.capturedRecords = _ from code_records d a i h tab tgt _]
    have hl := CoreResourceExecution.log2_le_of_le_power tab.data.size 0 (by simpa using ht)
    rw [show tab.data.size.log2=0 by omega]; omega
  apply hs.trans
  change _ ≤ surcharge B
  have hm := Nat.mul_le_mul hbase (show TableWordQuantum.tableReads p (TableWordPhase.outputs sel) ≤ 104*B by omega)
  have hn := Nat.mul_le_mul hrec (show 2*p.capturedRecords ≤ 12 by omega)
  unfold surcharge
  nlinarith only [hm,hn,Nat.zero_le (524288*B^3)]

noncomputable def queryUsage (ex : Option (Right d i h)) (j : ℕ) : Usage :=
  let old := CompactSearchExecution.queryUsage d a i h tab tgt ex j
  let p := source d a i h tab tgt ex
  let sel := CompactHybridPhase.selected d a i h tab tgt ex
  { classicalOps := old.classicalOps + (TableWordProgram.compile p).tableReads
    nativeEvents := CompactSearchExecution.ticketBits (Right d i h) + NativeSearchReflection.bits (Right d i h) +
      j*(NativeSearchReflection.reflectionEvents (Right d i h) + phaseEvents p sel)
    activeBits := old.activeBits + extraScratch d a i h tab tgt ex
    retainedRecords := old.retainedRecords }

private theorem query_work (ex : Option (Right d i h)) (j : ℕ) (ht : tab.data.size≤1) :
    (queryUsage d a i h tab tgt ex j).work ≤ (j+1)*(CompactExecutionBounds.workScale (q:=q) d i h tab+
      surcharge (querySize (q:=q) d i h tab)) := by
  let old := CompactSearchExecution.queryUsage d a i h tab tgt ex j
  let p := source d a i h tab tgt ex
  let sel := CompactHybridPhase.selected d a i h tab tgt ex
  let B := querySize (q:=q) d i h tab
  have hq := CompactExecutionBounds.query_work d a i h tab tgt ex j
  have he := (costs_bound d a i h tab tgt ex ht).1
  have hdom : (queryUsage d a i h tab tgt ex j).work ≤ old.work + j*phaseEvents p sel := by
    dsimp [queryUsage,old,CompactSearchExecution.queryUsage,Usage.work,source,p,sel]
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have hm := Nat.mul_le_mul_left j he
  calc
    _ ≤ _ := hdom
    _ ≤ (j+1)*CompactExecutionBounds.workScale (q:=q) d i h tab + j*surcharge B :=
      Nat.add_le_add hq hm
    _ ≤ _ := by
      change _ ≤ (j+1)*(CompactExecutionBounds.workScale (q:=q) d i h tab+surcharge B)
      rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

private theorem query_space (ex : Option (Right d i h)) (j : ℕ) (ht : tab.data.size≤1) :
    (queryUsage d a i h tab tgt ex j).SpaceBound
      (CompactExecutionBounds.activeCap (q:=q) d i h tab + surcharge (querySize (q:=q) d i h tab))
      (CompactExecutionBounds.recordsCap d i h tab) := by
  have ho := CompactExecutionBounds.query_space d a i h tab tgt ex j
  exact ⟨Nat.add_le_add ho.1 (costs_bound d a i h tab tgt ex ht).2,ho.2⟩

noncomputable def search (ex : Option (Right d i h)) : Execution (Option (Right d i h)) :=
  Execution.mixed (CompactSearchExecution.ticketLaw (Right d i h)) (fun t =>
    Execution.atom (PaperMarkerRead.lawAt d a i h hd hh tab tgt ex t.val)
      [.classical (CompactSearchExecution.ticketBits (Right d i h)), .quantumSearch t.val 0]
      (queryUsage d a i h tab tgt ex t.val))

private theorem search_output (ex : Option (Right d i h)) :
    (search d a hd i h hh tab tgt ex).output = ticketSearch d a i h hd hh tab tgt ex := by
  rw [search,Execution.mixed_output,ticketSearch]; simp only [Execution.atom_output]

private theorem search_work (ex : Option (Right d i h)) (ht : tab.data.size≤1) :
    (search d a hd i h hh tab tgt ex).WorkBound
      ((searchCap (Right d i h)*(CompactExecutionBounds.workScale (q:=q) d i h tab+
        surcharge (querySize (q:=q) d i h tab)) : ℕ) : ℝ) := by
  apply Execution.mixed_workBound
  intro t y
  exact_mod_cast (query_work d a i h tab tgt ex t.val ht).trans (Nat.mul_le_mul_right _ t.isLt)

private theorem search_space (ex : Option (Right d i h)) (ht : tab.data.size≤1) :
    (search d a hd i h hh tab tgt ex).SpaceBound
      (CompactExecutionBounds.activeCap (q:=q) d i h tab+surcharge (querySize (q:=q) d i h tab))
      (CompactExecutionBounds.recordsCap d i h tab) := by
  apply Execution.mixed_space
  intro t y
  exact query_space d a i h tab tgt ex t.val ht

noncomputable def afterFirst (o : Option (Right d i h)) : Execution (Option (Right d i h × Right d i h)) :=
  match o with
  | none => Execution.atom (pureLaw none) [] Usage.empty
  | some x => (search d a hd i h hh tab tgt (some x)).mapped (Option.map (fun y => (x,y)))

noncomputable def pair : Execution (Option (Right d i h × Right d i h)) :=
  (search d a hd i h hh tab tgt none).bind (afterFirst d a hd i h hh tab tgt)

private theorem pair_output : (pair d a hd i h hh tab tgt).output = pairLaw d a i h hd hh tab tgt := by
  rw [pair,Execution.bind_output,pairLaw,search_output]
  congr 1
  funext o
  cases o <;> simp only [afterFirst,Execution.atom_output,Execution.mapped_output,search_output]

private theorem pair_work (ht : tab.data.size≤1) : (pair d a hd i h hh tab tgt).WorkBound
    ((2*searchCap (Right d i h)*(CompactExecutionBounds.workScale (q:=q) d i h tab+
      surcharge (querySize (q:=q) d i h tab)) : ℕ) : ℝ) := by
  let K := searchCap (Right d i h)*(CompactExecutionBounds.workScale (q:=q) d i h tab+
    surcharge (querySize (q:=q) d i h tab))
  have hf (o) : (afterFirst d a hd i h hh tab tgt o).WorkBound (K:ℝ) := by
    cases o with
    | none =>
      intro y
      change ((0:ℕ):ℝ) ≤ (K:ℝ)
      simpa only [Nat.cast_zero] using (Nat.cast_nonneg K : (0:ℝ) ≤ _)
    | some x => exact search_work d a hd i h hh tab tgt (some x) ht
  have he := Execution.bind_workBound _ _ _ _ (search_work d a hd i h hh tab tgt none ht) hf
  unfold K at he
  simpa only [pair,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,two_mul,add_mul] using he

private theorem pair_space (ht : tab.data.size≤1) : (pair d a hd i h hh tab tgt).SpaceBound
    (CompactExecutionBounds.activeCap (q:=q) d i h tab+surcharge (querySize (q:=q) d i h tab))
    (CompactExecutionBounds.recordsCap d i h tab) := by
  apply Execution.bind_space
  · exact search_space d a hd i h hh tab tgt none ht
  · intro o
    cases o with
    | none => intro y; exact Usage.empty_space _ _
    | some x => exact search_space d a hd i h hh tab tgt (some x) ht

noncomputable def targetRun : Execution (Option (DigitBox d × DigitBox d)) :=
  (pair d a hd i h hh tab tgt).processed (CompactMeasuredExecution.postprocess d a i h tab tgt)
    (tab.data.size+16*(m+1))

theorem targetRun_output : (targetRun d a hd i h hh tab tgt).output =
    QuantumCompactSampler.capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code tab tgt := by
  rw [targetRun,Execution.processed_output,pair_output,←targetLaw_eq d a i h hd hh tab tgt]
  simp only [CompactMeasuredExecution.postprocess_value d a i h hh,targetLaw]

theorem targetRun_workBound (ht : tab.data.size≤1) : (targetRun d a hd i h hh tab tgt).WorkBound
    ((3*searchCap (Right d i h)*(CompactExecutionBounds.workScale (q:=q) d i h tab+
      surcharge (querySize (q:=q) d i h tab)) : ℕ) : ℝ) := by
  apply Execution.workBound_mono _ (Execution.processed_workBound _ _ _ _ _
    (pair_work d a hd i h hh tab tgt ht) (CompactMeasuredExecution.postprocess_cost d a i h tab tgt))
  let K := CompactExecutionBounds.workScale (q:=q) d i h tab + surcharge (querySize (q:=q) d i h tab)
  have hs : 1 ≤ searchCap (Right d i h) := Nat.one_le_pow _ _ (by decide)
  have hp : CompactMeasuredExecution.postprocessCap d i h tab ≤ K :=
    (CompactMeasuredExecution.postprocessCap_le_workScale (q:=q) d i h tab).trans (Nat.le_add_right _ _)
  have hx := Nat.mul_le_mul_right K hs
  change ((2*searchCap (Right d i h)*K:ℕ):ℝ)+_ ≤ ((3*searchCap (Right d i h)*K:ℕ):ℝ)
  exact_mod_cast (show 2*searchCap (Right d i h)*K+CompactMeasuredExecution.postprocessCap d i h tab ≤
    3*searchCap (Right d i h)*K by nlinarith)

theorem targetRun_space (ht : tab.data.size≤1) : (targetRun d a hd i h hh tab tgt).SpaceBound
    (CompactExecutionBounds.activeCap (q:=q) d i h tab+surcharge (querySize (q:=q) d i h tab))
    (CompactMeasuredExecution.recordsCap d i h tab) := by
  apply Execution.space_mono _ (Execution.processed_space _ _ _ _ _ (pair_space d a hd i h hh tab tgt ht)) le_rfl
  unfold CompactMeasuredExecution.recordsCap CompactExecutionBounds.recordsCap
  omega

theorem targetRun_zero (z : (targetRun d a hd i h hh tab tgt).History) :
    ((targetRun d a hd i h hh tab tgt).usage z).tableReads = 0 := by
  have hc (o) (z' : (afterFirst d a hd i h hh tab tgt o).History) :
      ((afterFirst d a hd i h hh tab tgt o).usage z').tableReads = 0 := by cases o <;> rfl
  change (0 + ((afterFirst d a hd i h hh tab tgt _).usage _).tableReads)+0=0
  exact (congrArg (fun x : ℕ => 0+x+0) (hc _ z.2))

end PESS.PaperNoReadTarget
