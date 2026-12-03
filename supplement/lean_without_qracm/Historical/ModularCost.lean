module

public import PESS.NativeSmallBoxSpace
public import PESS.NativeSmallBudget
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Specialization of the archived native modular program to one retained
record, population `2^m`, and an independently supplied modulus. All named
polynomials below are functions only of the binary dimension. -/
namespace PESSProof.Historical.ModularCost

open PESS PESS.CarryCore PESS.CompactBoxSplit PESS.QuantumUniformSolver
open PESS.NumericSamplerResources PESS.QuantumSourceCircuit PESS.QuantumPaddedExecution
open PESS.NativeCompactCost PESS.HybridExecution PESS.KernelStructure
open scoped BigOperators
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
attribute [local irreducible] NativeLoaderExecution.circuit NativeZeroReflection.circuit
  NumericSamplerResources.phaseGateCount NativeSearchReflection.reflectionEvents NativeSearchReflection.activeBits

variable {m q : ℕ} [NeZero q]

def inputScale (m : ℕ) := 8*(m+1)
def queryScale (m : ℕ) := 30*m+120
def queryWork (m : ℕ) := 2*(m+6)+2*(m+3)+52*queryScale m+(150*(m+4)+30)+
  524288*(queryScale m)^3+104*queryScale m

def localWork (m : ℕ) := NativeSamplerCost.inputPolynomial (inputScale m) + queryWork m

def bitCap (m : ℕ) := NativeSamplerSpace.inputPolynomial (inputScale m) +
  (m+6) + (16*(m+4)+4) + 32768*(queryScale m)^3

def initWork (m : ℕ) := 240*(m+1)^2+10*(m+1)+11

theorem local_cap (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m)
    (B : ℕ) (hB : B ∈ guessSchedule (2^m)) :
    let p := QuantumNumericSampler.precision B
    NativeSamplerCost.preparationEvents d a p B ≤ NativeSamplerCost.inputPolynomial (inputScale m) ∧
    NativeSamplerCost.zeroEvents q + 1 + NativeSamplerCost.measurementEvents (q:=q) p ≤
      NativeSamplerCost.inputPolynomial (inputScale m) ∧
    NativeSamplerSpace.activeBits d a p B ≤ NativeSamplerSpace.inputPolynomial (inputScale m) := by
  let p := QuantumNumericSampler.precision B
  let I := inputScale m
  have hb0 := (guess_bounds (2^m) B (by positivity) hB).2
  have hb : B ≤ 2^(m+1) := by rw [pow_succ]; omega
  have hr : sourceDimension q ≤ 2^(m+1) := by
    have hv := (sourceDimension_bounds q).2.le
    rw [pow_succ]; omega
  have hprec := precision_of_power_bound _ _ hb
  have hBLog := CoreResourceExecution.log2_le_of_le_power _ _ hb
  have hqLog := CoreResourceExecution.log2_le_of_le_power _ _ hq
  have hrLog := CoreResourceExecution.log2_le_of_le_power _ _ hr
  have hrnd := roundsTotal_le d hd
  rw [hM,Nat.log2_two_pow] at hrnd
  have hpar : LoaderWidthBound.parameter (q:=q) p B (sourceDimension q) d + 1 ≤ 12*(I+30) := by
    have hprod : (∏ i, d i).log2 = m := by change (StabilityProfile.boxPopulation d).log2 = m; rw [hM,Nat.log2_two_pow]
    unfold LoaderWidthBound.parameter
    unfold RawCoefficientCost.roundsTotal at hrnd
    dsimp [p,I,inputScale]; omega
  have hpow := Nat.pow_le_pow_left hpar 15
  have hmon : 10^18*(LoaderWidthBound.parameter (q:=q) p B (sourceDimension q) d+1)^15 ≤
      10^18*12^15*(I+30)^15 := by
    calc _ ≤ 10^18*(12*(I+30))^15 := Nat.mul_le_mul_left _ hpow
         _ = _ := by rw [mul_pow]; ring
  have hEvents (beta : Bool) := (NativeLoaderResources.event_polynomial p B (sourceDimension q) beta d a).trans hmon
  have hBits (beta : Bool) := (NativeLoaderResources.physicalBits_polynomial p B (sourceDimension q) beta d a).trans hmon
  have hindex := indexBits_le q m (NeZero.pos q) hq
  have htime := timeBits_le q m (NeZero.pos q) hq
  have hpI : p ≤ I+27 := by dsimp [p,I,inputScale]; omega
  have hrI : indexBits q ≤ I+5 := by dsimp [I,inputScale]; omega
  have htI : timeBits q ≤ 2*I+11 := by dsimp [I,inputScale]; omega
  have hphase := (phaseGateCount_bound q (timeBits q) (timeBits_valid q)).trans
    (Nat.mul_le_mul_left 6009 (Nat.pow_le_pow_left (show timeBits q+1 ≤ 2*I+12 by omega) 3))
  have hfixed := NativeSamplerCost.localCosts_of_bounds d a p B I (hEvents false) (hEvents true) hpI hrI htI hphase
  exact ⟨hfixed.1,hfixed.2,NativeSamplerSpace.activeBits_of_bounds d a p B I (hBits false) (hBits true)
    hpI hrI htI (by dsimp [I,inputScale]; omega) (by rw [QuantumNativeShift.qubit_count]; omega)⟩

theorem compact_caps (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m) (hN : 1 < StabilityProfile.boxPopulation d) :
    let c := choose d hd 1 (by omega) hN
    letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
    let tab := chosenTable d a hd 1 (by omega) hN
    CompactExecutionBounds.workScale (q:=q) d c.index c.lowSize tab ≤ queryWork m ∧
    CompactExecutionBounds.activeCap (q:=q) d c.index c.lowSize tab ≤ bitCap m ∧
    CompactMeasuredExecution.recordsCap d c.index c.lowSize tab ≤ 20*(m+1)+16 := by
  dsimp only
  let c := choose d hd 1 (by omega) hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let tab := chosenTable d a hd 1 (by omega) hN
  let R := Right d c.index c.lowSize
  let Q := CompactWordPredicateResources.querySize (q:=q) d c.index c.lowSize tab
  have hs := KernelCompactExecutionBounds.search_bits_of_population d hd c.index c.lowSize m hM.le
  have hqS : Q ≤ queryScale m := by
    have e := chosenQuerySize_bound d a hd 1 (by omega) hN m m hM.le hq
    change Q ≤ _ at e; unfold queryScale; omega
  have hq3 := Nat.pow_le_pow_left hqS 3
  have href := NativeSearchReflection.reflectionEvents_bound R
  have hb := NativeSearchReflection.activeBits_bound R
  have hsz : tab.data.size ≤ 1 := chosenTable_size d a hd 1 (by omega) hN
  have hlog := CoreResourceExecution.log2_le_of_le_power tab.data.size 0 (by simpa using hsz)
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
    rw [show tab.data.size.log2=0 by omega]; omega

/-- Full native work bound including split selection, dictionary preparation,
all numerical guesses, and both compact witness searches. -/
theorem modular_work (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m)
    (hclose : 2^m ≤ 2*q) (hN : 1 < StabilityProfile.boxPopulation d) :
    (NativeSmallBoxExecution.small d a hd 1 (by decide) hN (2^m)).WorkBound
      ((initWork m : ℝ) + 4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*(localWork m)) := by
  let c := choose d hd 1 (by decide) hN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let R := Right d c.index c.lowSize
  let tab := chosenTable d a hd 1 (by decide) hN
  let K := localWork m
  have hlocal (B : ℕ) (hb : B ∈ guessSchedule (2^m)) := local_cap d a hd hM hq B hb
  have hcomp := (compact_caps d a hd hM hq hN).1
  have hs := NativeSmallBudget.scheduleWork_bound d a c.index c.lowSize tab (guessSchedule (2^m)) K
    (fun B hb => (hlocal B hb).1.trans (Nat.le_add_right _ _))
    (fun B hb => (hlocal B hb).2.1.trans (Nat.le_add_right _ _))
    (hcomp.trans (Nat.le_add_left _ _))
  have he : ModularBoxSchedule.threshold (StabilityProfile.boxPopulation d) 1 = 2^m := by
    simp [ModularBoxSchedule.threshold,hM]
  have hi : QuantumNumericBoxSchedule.iterationBudget d hd 1 (by decide) hN =
      QuantumNumericSchedule.iterationBudget (R:=R) (2^m) := by
    unfold QuantumNumericBoxSchedule.iterationBudget; dsimp only; rw [he]
  have it := QuantumNumericBoxSchedule.iterationBudget_bound d hd 1 (by decide) hN
  rw [hi,he,hM,Nat.log2_two_pow] at it
  have ht : (QuantumNumericSchedule.iterationBudget (R:=R) (2^m) : ℝ) ≤
      262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)) := by
    apply it.trans
    simp only [Nat.cast_one,div_one]
    gcongr
    exact_mod_cast hclose
  have hsr : (NativeSmallExecution.scheduleWork d a c.index c.lowSize tab (guessSchedule (2^m)) : ℝ) ≤
      4*(QuantumNumericSchedule.iterationBudget (R:=R) (2^m) : ℝ)*(K:ℝ) := by exact_mod_cast hs
  have hsfinal := hsr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg K))
  have hc := ClassicalCompactChoice.chooseRun_cost d hd 1 (by decide) hN
  have hp := CompactPreprocessing.prepare_cost d a c.index c.lowSize
  have hleft := c.left_le
  have hlog := CoreResourceExecution.log2_le_of_le_power _ 0 (by simpa using hleft)
  have hp' : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2 ≤ 200*(m+1)^2 := by
    rw [show (place d c.index*c.lowSize).log2=0 by omega] at hp
    calc _ ≤ _ := hp
         _ ≤ _ := by simpa using hleft
  have hprefix : (ClassicalCompactChoice.chooseRun d hd 1 (by decide) hN).cost+
      (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+10*(m+1) ≤ initWork m := by
    norm_num at hc; unfold initWork; omega
  apply Execution.workBound_mono _ (NativeSmallBoxExecution.small_workBound d a hd 1 (by decide) hN (2^m))
  have hpreReal : (((ClassicalCompactChoice.chooseRun d hd 1 (by decide) hN).cost+
      (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+10*(m+1):ℕ):ℝ) ≤ (initWork m:ℝ) := by exact_mod_cast hprefix
  unfold NativeSmallBoxExecution.workBudget
  dsimp only
  change (((ClassicalCompactChoice.chooseRun d hd 1 _ hN).cost+
      (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).2+1+
      NativeSmallExecution.scheduleWork d a c.index c.lowSize tab (guessSchedule (2^m))+10*(m+1):ℕ):ℝ) ≤ _
  push_cast at hpreReal ⊢
  change _ ≤ 4*(262144*((m+2:ℕ):ℝ)*Real.sqrt (2*(q:ℝ)))*(localWork m:ℝ) at hsfinal
  push_cast at hsfinal
  linarith

/-- Active quantum bits are polynomial in the binary dimension and retained
classical records are linear. -/
theorem modular_space (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀i, 1 ≤ d i)
    (hM : StabilityProfile.boxPopulation d = 2^m) (hq : q ≤ 2^m)
    (hN : 1 < StabilityProfile.boxPopulation d) :
    (NativeSmallBoxExecution.small d a hd 1 (by decide) hN (2^m)).SpaceBound (bitCap m) (40*(m+1)+16) := by
  let c := choose d hd 1 (by decide) hN
  let tab := chosenTable d a hd 1 (by decide) hN
  have htab : (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1 = tab :=
    CompactPreprocessing.prepare_output d a c.index c.lowSize c.positive
  have hc := compact_caps d a hd hM hq hN
  have H := NativeSmallBoxExecution.fromChoice_space d a hd c (2^m) (bitCap m) (20*(m+1)+16)
    (fun B hB => (local_cap d a hd hM hq B hB).2.2.trans (by unfold bitCap; omega))
    (by rw [htab]; exact hc.2.1) (by rw [htab]; exact hc.2.2) (by omega)
  have hn : tab.data.size ≤ 1 := chosenTable_size d a hd 1 (by decide) hN
  have hfoot : NativeSmallBoxExecution.tableFootprint (m:=m) (CompactPreprocessing.prepareWithCost d a c.index c.lowSize).1.data.size ≤ 16*(m+1) := by
    rw [htab]; unfold NativeSmallBoxExecution.tableFootprint
    calc _ ≤ 8*(m+1)*2 := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  rw [NativeSmallBoxExecution.small,ClassicalCompactChoice.chooseRun_value]
  apply Execution.prepend_space
  · exact Execution.space_mono _ H le_rfl (by omega)
  · exact ⟨Nat.zero_le _, by change 10*(m+1) ≤ 40*(m+1)+16; omega⟩

end PESSProof.Historical.ModularCost
