import Historical.NoReadSchedule
import Historical.NoReadTarget

/-! End-to-end budget-one modular execution after ordinary-gate substitution.
The actual counted split and classical dictionary are constructed first.
At most one record is present, so the internal-duplicate branch is empty.
All subsequent numerical-source and target-search histories use zero
coherently addressed table reads. -/
namespace PESS.PaperNoReadModular

open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution QuantumUniformSolver
open KernelStructure StabilityProfile NativeCompactCost PESSProof.Historical.ModularCost
open PaperNoReadSchedule PaperNoReadTarget
open scoped BigOperators
set_option linter.style.haveILetI false
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000
attribute [local irreducible] NativeLoaderExecution.circuit NativeZeroReflection.circuit
  NumericSamplerResources.phaseGateCount NativeSearchReflection.reflectionEvents NativeSearchReflection.activeBits

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j,1≤d j)

private theorem singleton_clean {X : Type} (key : X → ℤ) (xs : List X)
    (h : (SortedDictionary.prepare key xs).data.size ≤ 1) :
    (SortedDictionary.prepare key xs).collision = none := by
  change (SortedDictionary.sorted key xs).toArray.size ≤ 1 at h
  simp only [List.size_toArray] at h
  change SortedDictionary.adjacent key (SortedDictionary.sorted key xs) = none
  generalize SortedDictionary.sorted key xs = ys at h ⊢
  cases ys with
  | nil => rfl
  | cons y ys => cases ys with
    | nil => rfl
    | cons z zs => simp at h

private noncomputable def stage (i : Fin m) (h : ℕ) (hh : 0<h) [Nonempty (Right d i h)]
    (tab : SortedDictionary.Prepared (LowDigits d i h)) :=
  PaperNoReadSchedule.schedule d a (PaperNoReadTarget.targetRun d a hd i h hh tab)
    (guessSchedule (2^m)) (NativeNumericSchedule.guesses_positive _)

private def setupUsage (m N cost : ℕ) : Usage :=
  {classicalOps := cost, retainedRecords := 10*(m+1)+NativeSmallBoxExecution.tableFootprint (m:=m) N}

private noncomputable def fromChoice (c : Choice d 1) (cost : ℕ) : Execution (Option (DigitBox d × DigitBox d)) :=
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let prepared := CompactPreprocessing.prepareWithCost d a c.index c.lowSize
  ((stage d a hd c.index c.lowSize c.positive prepared.1).retain
    (NativeSmallBoxExecution.tableFootprint (m:=m) prepared.1.data.size)).prepend []
      (setupUsage m prepared.1.data.size (cost+prepared.2+1))

noncomputable def small (hN : 1 < boxPopulation d) : Execution (Option (DigitBox d × DigitBox d)) :=
  let cr := ClassicalCompactChoice.chooseRun d hd 1 (by decide) hN
  fromChoice d a hd cr.value cr.cost

theorem small_output (hN : 1 < boxPopulation d) :
    (small d a hd hN).output = (NativeSmallBoxExecution.small d a hd 1 (by decide) hN (2^m)).output := by
  rw [small,ClassicalCompactChoice.chooseRun_value,fromChoice,Execution.prepend_output,Execution.retain_output]
  let c := choose d hd 1 (by decide) hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let tab := chosenTable d a hd 1 (by decide) hN
  have htab : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 = tab :=
    CompactPreprocessing.prepare_output d a c.index c.lowSize c.positive
  have hs : tab.data.size ≤ 1 := chosenTable_size d a hd 1 (by decide) hN
  have clean : tab.collision = none := singleton_clean _ _ hs
  change (stage d a hd c.index c.lowSize c.positive _).output = _
  rw [htab,stage,PaperNoReadSchedule.schedule_output d a hd c.index c.lowSize c.positive tab _ _ _
    (PaperNoReadTarget.targetRun_output d a hd c.index c.lowSize c.positive tab)]
  rw [NativeSmallBoxExecution.small_output,NativeCompactSchedule.smallLaw]
  dsimp only [tab,chosenTable,c] at clean
  rw [clean]
  rfl

theorem small_zero (hN : 1 < boxPopulation d) : Zero (small d a hd hN) := by
  rw [small,ClassicalCompactChoice.chooseRun_value,fromChoice]
  let c := choose d hd 1 (by decide) hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  apply zero_prepend _ _ _ _ rfl
  apply zero_retain
  apply PaperNoReadSchedule.schedule_zero
  intro y; exact PaperNoReadTarget.targetRun_zero _ _ _ _ _ _ _ y

private theorem setup_cap (hN : 1 < boxPopulation d) :
    let cr := ClassicalCompactChoice.chooseRun d hd 1 (by decide) hN
    let c := choose d hd 1 (by decide) hN
    cr.cost+(CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1 ≤ initWork m := by
  dsimp only
  let c := choose d hd 1 (by decide) hN
  have hc := ClassicalCompactChoice.chooseRun_cost d hd 1 (by decide) hN
  have hp := CompactPreprocessing.prepare_cost d a c.index c.lowSize
  have hleft := c.left_le
  have hlog := CoreResourceExecution.log2_le_of_le_power _ 0 (by simpa using hleft)
  rw [show (place d c.index*c.lowSize).log2=0 by omega] at hp
  have hk : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2 ≤ 200*(m+1)^2 :=
    hp.trans (by simpa using hleft)
  change _+(CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1 ≤ _
  norm_num at hc; unfold initWork; omega

theorem small_resources (hN : 1 < boxPopulation d)
    (hM : boxPopulation d = 2^m) (hq : q ≤ 2^m) (hclose : 2^m ≤ 2*q) :
    let E := small d a hd hN
    E.WorkBound ((initWork m:ℝ)+4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*
      ((localWork m + surcharge (queryScale m):ℕ):ℝ)) ∧
    E.SpaceBound (bitCap m + surcharge (queryScale m)) (40*(m+1)+16) := by
  dsimp only
  let cr := ClassicalCompactChoice.chooseRun d hd 1 (by decide) hN
  let c := choose d hd 1 (by decide) hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let R := Right d c.index c.lowSize
  let tab := chosenTable d a hd 1 (by decide) hN
  let tgt := PaperNoReadTarget.targetRun d a hd c.index c.lowSize c.positive tab
  let Q := CompactWordPredicateResources.querySize (q:=q) d c.index c.lowSize tab
  let K := localWork m
  let L := surcharge (queryScale m)
  let budget := 4*(QuantumNumericSchedule.iterationBudget (R:=R) (2^m))*(K+L)
  let prep := CompactPreprocessing.prepareWithCost d a c.index c.lowSize
  have htab : prep.1 = tab := CompactPreprocessing.prepare_output d a c.index c.lowSize c.positive
  have hs : tab.data.size ≤ 1 := chosenTable_size d a hd 1 (by decide) hN
  have hqS : Q ≤ queryScale m := by
    have e := chosenQuerySize_bound d a hd 1 (by decide) hN m m hM.le hq
    change Q ≤ _ at e; unfold queryScale; omega
  have hL : surcharge Q ≤ L := surcharge_mono hqS
  have hcomp := compact_caps d a hd hM hq hN
  have hlocal (B : ℕ) (hb : B ∈ guessSchedule (2^m)) := local_cap d a hd hM hq B hb
  have ht (y : ZMod q) : (tgt y).WorkBound ((3*SearchExecution.searchCap R*
      (CompactExecutionBounds.workScale (q:=q) d c.index c.lowSize tab+L):ℕ):ℝ) := by
    apply Execution.workBound_mono _ (PaperNoReadTarget.targetRun_workBound d a hd c.index c.lowSize c.positive tab y hs)
    exact_mod_cast Nat.mul_le_mul_left (3*SearchExecution.searchCap R)
      (Nat.add_le_add_left hL (CompactExecutionBounds.workScale (q:=q) d c.index c.lowSize tab))
  have Hwork : (stage d a hd c.index c.lowSize c.positive tab).WorkBound (budget:ℝ) :=
    PaperNoReadSchedule.schedule_work d a c.index c.lowSize tab tgt _ _ K L
      (fun B hb => (hlocal B hb).1.trans (Nat.le_add_right _ _))
      (fun B hb => (hlocal B hb).2.1.trans (Nat.le_add_right _ _))
      (hcomp.1.trans (Nat.le_add_left _ _)) ht
  have Hspace : (stage d a hd c.index c.lowSize c.positive tab).SpaceBound (bitCap m+L) (20*(m+1)+16) := by
    apply PaperNoReadSchedule.schedule_space
    · intro B hb; exact (hlocal B hb).2.2.trans (by unfold bitCap; omega)
    · intro y
      apply Execution.space_mono _ (PaperNoReadTarget.targetRun_space d a hd c.index c.lowSize c.positive tab y hs)
      · exact Nat.add_le_add hcomp.2.1 hL
      · exact hcomp.2.2
  have he : ModularBoxSchedule.threshold (boxPopulation d) 1 = 2^m := by
    simp [ModularBoxSchedule.threshold,hM]
  have hi : QuantumNumericBoxSchedule.iterationBudget d hd 1 (by decide) hN =
      QuantumNumericSchedule.iterationBudget (R:=R) (2^m) := by
    unfold QuantumNumericBoxSchedule.iterationBudget; dsimp only; rw [he]
  have it := QuantumNumericBoxSchedule.iterationBudget_bound d hd 1 (by decide) hN
  rw [hi,he,hM,Nat.log2_two_pow] at it
  have hiter : (QuantumNumericSchedule.iterationBudget (R:=R) (2^m) : ℝ) ≤
      262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)) := by
    apply it.trans
    simp only [Nat.cast_one,div_one]
    gcongr
    exact_mod_cast hclose
  have hsched : (budget:ℝ) ≤ 4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*((K+L:ℕ):ℝ) := by
    dsimp only [budget]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
  have hinit : cr.cost+prep.2+1 ≤ initWork m := setup_cap d a hd hN
  have hfoot : NativeSmallBoxExecution.tableFootprint (m:=m) tab.data.size ≤ 16*(m+1) := by
    unfold NativeSmallBoxExecution.tableFootprint
    calc _ ≤ 8*(m+1)*2 := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  rw [small,ClassicalCompactChoice.chooseRun_value,fromChoice]
  rw [show (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 = tab from htab]
  constructor
  · apply Execution.workBound_mono _ (Execution.prepend_workBound _ _ _ _ Hwork)
    change ((cr.cost+prep.2+1:ℕ):ℝ)+(budget:ℝ) ≤ _
    exact add_le_add (by exact_mod_cast hinit) hsched
  · apply Execution.prepend_space
    · exact Execution.space_mono _ (Execution.retain_space _ _ _ _ Hspace) le_rfl (by omega)
    · exact ⟨Nat.zero_le _, by change 10*(m+1)+_ ≤ _; omega⟩

end PESS.PaperNoReadModular
