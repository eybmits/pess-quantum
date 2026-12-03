import Historical.ModularCost
import PESS.NativeCyclicResources

/-! Native simple-sampler branch for every memory budget. The threshold
is fixed before sampling. A separate large-excess solver handles its
complement. Coherent dictionary queries are charged by the archived model. -/
namespace PESS.PaperWindowSmall
open scoped BigOperators
open CarryCore CompactBoxSplit QuantumUniformSolver NumericSamplerResources QuantumSourceCircuit QuantumPaddedExecution
open NativeCompactCost HybridExecution KernelStructure StabilityProfile PESSProof.Historical.ModularCost
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
attribute [local irreducible] NativeLoaderExecution.circuit NativeZeroReflection.circuit
  NumericSamplerResources.phaseGateCount NativeSearchReflection.reflectionEvents NativeSearchReflection.activeBits
variable {m q : ℕ} [NeZero q]

def setup (m : ℕ) := 400*(m+2)^3
def searchTime (m : ℕ) := 4*262144*(m+2)*localWork m
def records (m S : ℕ) := 64*S*(m+2)

private theorem query_caps (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m) (S : ℕ) (hS : 1 ≤ S) (hN : S < StabilityProfile.boxPopulation d) :
    let c := choose d hd S hS hN
    letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
    let tab := chosenTable d a hd S hS hN
    CompactExecutionBounds.workScale (q:=q) d c.index c.lowSize tab ≤ queryWork m ∧
    CompactExecutionBounds.activeCap (q:=q) d c.index c.lowSize tab ≤ bitCap m ∧
    CompactMeasuredExecution.recordsCap d c.index c.lowSize tab ≤ 40*S*(m+2) := by
  dsimp only
  let c := choose d hd S hS hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let tab := chosenTable d a hd S hS hN
  let R := Right d c.index c.lowSize
  let Q := CompactWordPredicateResources.querySize (q:=q) d c.index c.lowSize tab
  have hs := KernelCompactExecutionBounds.search_bits_of_population d hd c.index c.lowSize m hM.le
  have hqS : Q ≤ queryScale m := by
    have e := chosenQuerySize_bound d a hd S hS hN m m hM.le hq
    change Q ≤ _ at e; unfold queryScale; omega
  have hq3 := Nat.pow_le_pow_left hqS 3
  have href := NativeSearchReflection.reflectionEvents_bound R
  have hb := NativeSearchReflection.activeBits_bound R
  have hsz : tab.data.size ≤ S := chosenTable_size d a hd S hS hN
  have hlog := CoreResourceExecution.log2_le_of_le_power tab.data.size m (hsz.trans (hN.le.trans hM.le))
  obtain ⟨hr,ht⟩ := hs
  change NativeSearchReflection.bits R ≤ _ at hr
  change CompactSearchExecution.ticketBits R ≤ _ at ht
  constructor
  · change 2*CompactSearchExecution.ticketBits R + 2*NativeSearchReflection.bits R + 52*Q +
      NativeSearchReflection.reflectionEvents R + 524288*Q^3 + 104*Q ≤ _
    unfold queryWork; omega
  constructor
  · change max (CompactSearchExecution.ticketBits R) (max (NativeSearchReflection.activeBits R) (32768*Q^3)) ≤ _
    unfold bitCap; exact max_le (by omega) (max_le (by omega) (by omega))
  · change 2*(tab.data.size*(tab.data.size.log2+2)+1)+tab.data.size+2*m+16*(m+1) ≤ _
    have hm := Nat.mul_le_mul hsz (Nat.add_le_add_right hlog 2)
    have hh := Nat.le_mul_of_pos_left (m+2) (by omega : 0<S)
    have hh' := Nat.le_mul_of_pos_right S (by omega : 0<m+2)
    nlinarith only [hm,hh,hh',hsz]


theorem bounds (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i,1≤d i)
    (hM : boxPopulation d=2^m) (hq : q ≤ 2^m) (S : ℕ) (hS : 1≤S) (hN : S<boxPopulation d) :
    let D := ModularBoxSchedule.threshold (boxPopulation d) S
    let E := NativeSmallBoxExecution.small d a hd S hS hN D
    E.WorkBound ((setup m:ℝ)*S+(searchTime m:ℝ)*Real.sqrt ((boxPopulation d:ℝ)/S)) ∧
    E.SpaceBound (bitCap m) (records m S) := by
  dsimp only
  let D := ModularBoxSchedule.threshold (boxPopulation d) S
  let c := choose d hd S hS hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let tab := chosenTable d a hd S hS hN
  have hdle : D ≤ boxPopulation d := (ceilDiv_le_iff_le_mul (by omega : 0<S)).mpr
    (Nat.le_mul_of_pos_left _ (by omega : 0<S))
  have hlog := CoreResourceExecution.log2_le_of_le_power D m (hdle.trans hM.le)
  have sub (B : ℕ) (hb : B ∈ guessSchedule D) : B ∈ guessSchedule (2^m) := by
    simp only [guessSchedule,List.mem_map,List.mem_range,Nat.log2_two_pow] at hb ⊢
    obtain ⟨j,hj,rfl⟩ := hb; exact ⟨j,by omega,rfl⟩
  have hlocal (B : ℕ) (hb : B ∈ guessSchedule D) := local_cap d a hd hM hq B (sub B hb)
  have caps := query_caps d a hd hM hq S hS hN
  have htab : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 = tab :=
    CompactPreprocessing.prepare_output d a c.index c.lowSize c.positive
  have size : tab.data.size ≤ S := chosenTable_size d a hd S hS hN
  constructor
  · have sc := NativeSmallBudget.scheduleWork_bound d a c.index c.lowSize tab (guessSchedule D) (localWork m)
      (fun B hb => (hlocal B hb).1.trans (Nat.le_add_right _ _))
      (fun B hb => (hlocal B hb).2.1.trans (Nat.le_add_right _ _)) (caps.1.trans (Nat.le_add_left _ _))
    have it := QuantumNumericBoxSchedule.iterationBudget_bound d hd S hS hN
    change (QuantumNumericSchedule.iterationBudget (R:=Right d c.index c.lowSize) D:ℝ) ≤ _ at it
    have itr : (QuantumNumericSchedule.iterationBudget (R:=Right d c.index c.lowSize) D:ℝ) ≤
        262144*((m+2:ℕ):ℝ)*Real.sqrt ((boxPopulation d:ℝ)/S) :=
      it.trans (by gcongr)
    have sr : (NativeSmallExecution.scheduleWork d a c.index c.lowSize tab (guessSchedule D):ℝ) ≤
        4*(QuantumNumericSchedule.iterationBudget (R:=Right d c.index c.lowSize) D:ℝ)*(localWork m:ℝ) :=
      by exact_mod_cast sc
    have total := sr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left itr (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _))
    have left := c.left_le
    have lp := CoreResourceExecution.log2_le_of_le_power _ m (left.trans (hN.le.trans hM.le))
    have ls := CoreResourceExecution.log2_le_of_le_power S m (hN.le.trans hM.le)
    have hc := ClassicalCompactChoice.chooseRun_cost d hd S hS hN
    have hp := CompactPreprocessing.prepare_cost d a c.index c.lowSize
    have prep : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2 ≤ 200*(m+2)^3*S := by
      apply hp.trans
      calc _ ≤ 200*(m+2)^2*(m+2)*S := by gcongr <;> omega
           _ = _ := by ring
    have setup_bound : (ClassicalCompactChoice.chooseRun d hd S hS hN).cost +
        (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+10*(m+1) ≤ setup m*S := by
      have hs3 := Nat.mul_le_mul_left ((m+2)^3) hS
      unfold setup
      nlinarith only [hc,prep,ls,hs3,Nat.zero_le (m^3),Nat.zero_le (m^2)]
    apply Execution.workBound_mono _ (NativeSmallBoxExecution.small_workBound _ _ _ _ _ _ _)
    unfold NativeSmallBoxExecution.workBudget
    dsimp only
    change (((ClassicalCompactChoice.chooseRun d hd S hS hN).cost+
        (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+
        NativeSmallExecution.scheduleWork d a c.index c.lowSize tab (guessSchedule D)+10*(m+1):ℕ):ℝ) ≤ _
    have su : (((ClassicalCompactChoice.chooseRun d hd S hS hN).cost+
        (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+10*(m+1):ℕ):ℝ) ≤ (setup m:ℝ)*S :=
      by exact_mod_cast setup_bound
    unfold searchTime
    push_cast at su total ⊢
    linarith
  · have ss : m+2 ≤ S*(m+2) := Nat.le_mul_of_pos_left _ (by omega)
    have orig := NativeSmallBoxExecution.fromChoice_space d a hd c D (bitCap m) (40*S*(m+2))
      (fun B hb => (hlocal B hb).2.2.trans (by unfold bitCap; omega))
      (by rw [htab]; exact caps.2.1) (by rw [htab]; exact caps.2.2) (by nlinarith only [ss])
    have hf : NativeSmallBoxExecution.tableFootprint (m:=m) (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1.data.size ≤
        16*S*(m+2) := by
      rw [htab]; unfold NativeSmallBoxExecution.tableFootprint
      calc _ ≤ 8*(m+2)*(2*S) := by gcongr <;> omega
           _ = _ := by ring
    rw [NativeSmallBoxExecution.small,ClassicalCompactChoice.chooseRun_value]
    apply Execution.prepend_space
    · apply Execution.space_mono _ orig le_rfl; unfold records; nlinarith only [hf,Nat.zero_le (S*(m+2))]
    · exact ⟨Nat.zero_le _, by change 10*(m+1) ≤ records m S; unfold records; nlinarith only [ss]⟩

end PESS.PaperWindowSmall
