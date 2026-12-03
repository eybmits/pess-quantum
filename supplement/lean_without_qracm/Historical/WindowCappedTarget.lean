import Historical.WindowCappedLookup

/-! Single-target search on a mixed-radix box. Splitting at a whole-digit
boundary makes any left representative with the required key interchangeable.
The actual native compact search can thus use a table containing duplicate
keys. Its measured right rank is decoded, looked up and recombined. -/
namespace PESS.WindowCappedTarget
open CarryCore CompactBoxSplit CompactDictionary DenseBin DenseAlgorithmLaw
open QuantumCompactSampler HybridExecution ClassicalCoordinates CompactWordSearch
open WindowCappedLookup
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 2000000
attribute [local irreducible] CompactExecutionBounds.workScale CompactPreprocessing.prepareWithCost
variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)
variable (hd : ∀j,1≤d j) (i : Fin m)
abbrev tab := (CompactPreprocessing.prepareWithCost d a i 1).1
abbrev D := CompactBoxSplit.split d a i 1 (by decide)
abbrev retrieve (target : ZMod q) :=
  capturedRecover (D d a i) ModularBoxSchedule.code (tab d a i) target

theorem retrieve_sound (target : ZMod q) (r : Right d i 1) (x : DigitBox d)
    (h : retrieve d a i target r=some x) : (D d a i).value x = target := by
  let s := D d a i
  let ky := fun l => ModularBoxSchedule.code (s.leftKey l)
  change (SortedDictionary.lookup ky (tab d a i) (ModularBoxSchedule.code (target-s.rightKey r))).bind
    (fun l => s.decode (l,r)) = some x at h
  obtain ⟨l,found,dec⟩ := Option.bind_eq_some_iff.mp h
  have e := representative_sound ky (tab d a i) _ l found
  have eq : s.leftKey l=target-s.rightKey r := ModularBoxSchedule.code_injective e
  change s.value x=target
  rw [s.additive x,s.encode_decode l r x dec]
  change s.leftKey l+s.rightKey r=_
  rw [eq,sub_add_cancel]

theorem retrieve_complete (target : ZMod q) (x : DigitBox d) (hit : (D d a i).value x=target) :
    ∃ u, retrieve d a i target ((D d a i).encode x).2=some u := by
  let s := D d a i
  let ky := fun l => ModularBoxSchedule.code (s.leftKey l)
  let left := (s.encode x).1
  let right := (s.encode x).2
  have tgt : s.leftKey left=target-s.rightKey right := eq_sub_iff_add_eq.mpr ((s.additive x).symm.trans hit)
  obtain ⟨l,ok,_⟩ := representative ky (leftInputs d i 1) left (leftInputs_complete ..)
  change SortedDictionary.lookup ky (prepared s ModularBoxSchedule.code (leftInputs d i 1)) (ky left)=some l at ok
  rw [←CompactPreprocessing.prepare_output d a i 1 (by decide)] at ok
  change SortedDictionary.lookup ky (tab d a i) (ModularBoxSchedule.code (s.leftKey left))=some l at ok
  rw [tgt] at ok
  have lhs : l.val i=0 := by have H := l.property.2.1; omega
  have high : right.val i=x.val i := by simp [right,s,CompactBoxSplit.split,encode,highCoords]
  have valid : l.val i+1*right.val i < d i := by rw [lhs,high,one_mul,zero_add]; exact x.property i
  change ∃u, (SortedDictionary.lookup ky (tab d a i) (ModularBoxSchedule.code (target-s.rightKey right))).bind
    (fun v => decode d i 1 (v,right))=some u
  rw [ok,Option.bind_some]
  unfold decode
  rw [dite_eq_left valid]
  exact ⟨_,rfl⟩

variable [Nonempty (Right d i 1)]

def post (target : ZMod q) : Option (Right d i 1) → Run (Option (DigitBox d))
  | none => ⟨none,[.write]⟩
  | some r =>
    let rank := CompactMeasuredExecution.decodeMeasured d i 1 r
    let got := ClassicalCompactPostprocess.recover d a i 1 (tab d a i) target rank.value
    ⟨got.value,rank.trace++got.trace⟩

theorem post_value (target : ZMod q) (o : Option (Right d i 1)) :
    (post d a i target o).value=o.bind (retrieve d a i target) := by
  cases o with
  | none => rfl
  | some r =>
    simp only [post,CompactMeasuredExecution.decodeMeasured_value,Option.bind_some]
    exact ClassicalCompactPostprocess.recover_correct d a i 1 (by decide) _ _ _

def postCap := 10*(m+1)^2+50*(m+1)*((tab d a i).data.size.log2+1)+1

theorem post_cost (target : ZMod q) (o : Option (Right d i 1)) :
    (post d a i target o).cost ≤ postCap d a i := by
  cases o with
  | none => change 1≤_+1; omega
  | some r =>
    have hc := CompactMeasuredExecution.decodeMeasured_cost d i 1 r
    have ht := ClassicalCompactPostprocess.recover_cost d a i 1 (tab d a i) target
      (CompactMeasuredExecution.decodeMeasured d i 1 r).value
    change ((CompactMeasuredExecution.decodeMeasured d i 1 r).trace++_).length ≤ _
    rw [List.length_append]
    exact (Nat.add_le_add hc ht).trans (Nat.le_succ _)

def search (target : ZMod q) :=
  let query := CompactSearchExecution.search d a hd i 1 (by decide) (tab d a i) target none
  (query.processed (post d a i target) ((tab d a i).data.size+16*(m+1))).prepend []
    {classicalOps := (CompactPreprocessing.prepareWithCost d a i 1).2,
     retainedRecords := 10*(m+1)*((tab d a i).data.size+1)}

theorem output (target : ZMod q) : (search d a hd i target).output =
    mapLaw (searchLaw (fun r => (retrieve d a i target r).isSome) (SearchExecution.searchCap (Right d i 1)))
      (fun o => o.bind (retrieve d a i target)) := by
  rw [search,Execution.prepend_output,Execution.processed_output,CompactSearchExecution.search_output]
  have e : CompactWordSearch.domainPredicate d a i 1 (by decide) (tab d a i) target none =
      fun r => (retrieve d a i target r).isSome := by
    funext r
    change ((retrieve d a i target r).isSome && true)=_
    rw [Bool.and_true]
  simp only [post_value,e]

theorem success (target : ZMod q) (x : DigitBox d) (hit : (D d a i).value x=target) :
    (1:ℝ)/4≤DenseAlgorithmLaw.success (search d a hd i target).output := by
  obtain ⟨u,found⟩ := retrieve_complete d a i target x hit
  rw [output,recovered_success]
  apply SearchExecution.search_success
  exact ⟨_,by rw [found]; rfl⟩

def work : ℕ :=
  (CompactPreprocessing.prepareWithCost d a i 1).2 +
    (SearchExecution.searchCap (Right d i 1)*CompactExecutionBounds.workScale (q:=q) d i 1 (tab d a i)
     + postCap d a i)

theorem work_bound (target : ZMod q) : (search d a hd i target).WorkBound (work d a i:ℝ) := by
  let t := tab d a i
  let query := CompactSearchExecution.search d a hd i 1 (by decide) t target none
  let f := post d a i target
  let records := t.data.size+16*(m+1)
  let qops := SearchExecution.searchCap (Right d i 1)*CompactExecutionBounds.workScale (q:=q) d i 1 t
  let ops : Usage := {classicalOps := (CompactPreprocessing.prepareWithCost d a i 1).2, retainedRecords := 10*(m+1)*(t.data.size+1)}
  have base : query.WorkBound (qops:ℝ) := CompactExecutionBounds.search_workBound d a hd i 1 (by decide) t target none
  have b := Execution.processed_workBound query f records (postCap d a i) _ base (post_cost d a i target)
  have done := Execution.prepend_workBound (query.processed f records) [] ops _ b
  unfold search work
  change (Execution.prepend (Execution.processed query f records) [] ops).WorkBound
    ((((CompactPreprocessing.prepareWithCost d a i 1).2+(qops+postCap d a i)):ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_add]
  exact done

end
end PESS.WindowCappedTarget
