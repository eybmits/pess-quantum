module

public import PESS.NativeCyclicResources
public import PESS.ClassicalKernelTransport
public import PESS.HybridClassicalExecution

@[expose] public section

/-!
# The implemented dense stage of the modular kernel solver

The augmented digit program is constructed by the counted classical routine.
The full native dense execution then runs on that program.  Each measured
witness is projected and decoded by the explicit coordinate routines, so the
result is already a kernel input.  The outer modular solver performs the
original-instance recovery once, after either modular branch succeeds.
-/

namespace PESS.NativeKernelDense

open CountingDigits CountingEncoding CountingCyclic CountingBitAdditive HybridExecution
open CoreProductEncoding MainResourceBounds StabilityFourier StabilityProfile StabilityDispatch
open StabilityReductions StabilityBranchBudget ClassicalCoordinates DenseAlgorithmLaw

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {m : ℕ}
variable (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
variable (hpess : boxSpan d a + 1 < boxPopulation d)

local instance kernelNeZero : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
  ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩

abbrev Domain := KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape

def digits := ModularProductSolver.digits (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
  (IntegerAlgorithm.kernelDescription d a hd ha hpess)

abbrev Padded := InputBox (NativeCyclicResources.kernelProgram d a hd ha hpess)

def decode (x : Padded d a hd ha hpess) : Run (Domain d a hd ha hpess) :=
  ClassicalKernelTransport.kernelPaddedDecode (orderedD d a) (orderedA d a)
    (fun i => le_trans (by decide) (hd (StabilityOrdering.ordering d a i)))
    (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property
    (paddingHeight (digits d a hd ha hpess)) (DenseAlgorithmCyclic.paddingHeight_pos _)
    x

theorem decode_value (x : Padded d a hd ha hpess) :
    (decode d a hd ha hpess x).value =
      (ModularProductSolver.cyclicEquiv (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
        (IntegerAlgorithm.kernelDescription d a hd ha hpess)).symm
        (project (digits d a hd ha hpess) (paddingHeight (digits d a hd ha hpess))
          (DenseAlgorithmCyclic.paddingHeight_pos _) x) :=
  ClassicalKernelTransport.kernelPaddedDecode_value _ _ _ _ _ _ _ x

theorem decode_cost (x : Padded d a hd ha hpess) :
    (decode d a hd ha hpess x).cost = 8*m :=
  ClassicalKernelTransport.kernelPaddedDecode_cost _ _ _ _ _ _ _ x

def decodePair : Option (Padded d a hd ha hpess × Padded d a hd ha hpess) →
    Run (Option (Domain d a hd ha hpess × Domain d a hd ha hpess))
  | none => ⟨none, [.compare]⟩
  | some (x,y) =>
      let left := decode d a hd ha hpess x
      let right := decode d a hd ha hpess y
      ⟨some (left.value, right.value), [.compare] ++ left.trace ++ right.trace⟩

theorem decodePair_value (o) :
    (decodePair d a hd ha hpess o).value =
      o.map (fun xy => ((decode d a hd ha hpess xy.1).value,
        (decode d a hd ha hpess xy.2).value)) := by cases o <;> rfl

theorem decodePair_cost (o) : (decodePair d a hd ha hpess o).cost ≤ 16*m+1 := by
  cases o with
  | none => simp [decodePair, Run.cost]
  | some pair =>
      have hx := decode_cost d a hd ha hpess pair.1
      have hy := decode_cost d a hd ha hpess pair.2
      simp only [decodePair, Run.cost, List.length_append, List.length_cons,
        List.length_nil] at *
      omega

noncomputable def paddedRun (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) :
    Execution (Option (Padded d a hd ha hpess × Padded d a hd ha hpess)) :=
  DenseHybridRun.run (NativeCyclicResources.kernelProgram d a hd ha hpess) (2*S)
    (paddingExcess (digits d a hd ha hpess)
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (by omega) (DenseAlgorithmCyclic.padded_budget_lt _ S
      (by simpa only [digits, ModularProductSolver.cyclic_card, kernelPopulation] using hSM))

def setupUse : Usage :=
  let setup := ClassicalCyclicProgram.construct
    (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
    (IntegerAlgorithm.kernelDescription d a hd ha hpess)
  { classicalOps := setup.2, retainedRecords := setup.2 }

noncomputable def run (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) :
    Execution (Option (Domain d a hd ha hpess × Domain d a hd ha hpess)) :=
  ((paddedRun d a hd ha hpess S hS hSM).processed
    (decodePair d a hd ha hpess) (16*m+1)).prepend [] (setupUse d a hd ha hpess)

/-- The constructed descriptor is precisely the descriptor compiled in every
selected dense predicate. -/
theorem setup_program :
    (ClassicalCyclicProgram.construct
      (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
      (IntegerAlgorithm.kernelDescription d a hd ha hpess)).1 =
      NativeCyclicResources.kernelProgram d a hd ha hpess :=
  ClassicalCyclicProgram.construct_value _

theorem run_output (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) :
    (run d a hd ha hpess S hS hSM).output =
      ModularProductSolver.dense (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
        (IntegerAlgorithm.kernelDescription d a hd ha hpess) S
        (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) hS hSM := by
  rw [run, Execution.prepend_output, Execution.processed_output]
  unfold paddedRun
  erw [DenseHybridRun.run_output]
  unfold ModularProductSolver.dense DenseAlgorithmCyclic.solver AlgorithmComposition.push
  apply DenseAlgorithmTape.law_eq_of_expect
  intro f
  simp only [DenseAlgorithmLaw.map_expect]
  congr 1
  funext o
  rw [decodePair_value]
  cases o with
  | none => rfl
  | some pair => simp only [Option.map_some, decode_value]; rfl

def workCoefficient : ℕ := 10^40
def bitCoefficient : ℕ := 10^20
def recordCoefficient : ℕ := 10^30

theorem paddedRun_work (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) (hquarter : S^4 ≤ boxPopulation d)
    (hbranch : visible d a*S ≤ H*boxPopulation d) :
    (paddedRun d a hd ha hpess S hS hSM).WorkBound
      ((68719476736000 * (2 * 1601 * 4398046511104 * 9^6) : ℝ) *
        (inputBits d a+10 : ℕ)^10 * (Real.sqrt (boxPopulation d)/S)) := by
  let M := kernelPopulation d a hd ha hpess
  let Delta := ModularBoxSchedule.threshold M S
  let ds := digits d a hd ha hpess
  have hcard : Fintype.card (DenseAlgorithmCyclic.Original ds) = M :=
    ModularProductSolver.cyclic_card _
  have hsm : S < Fintype.card (DenseAlgorithmCyclic.Original ds) := by rw [hcard]; exact hSM
  have hM : 0 < M := by omega
  have hDelta : 0 < Delta := ModularBoxSchedule.threshold_pos M S hM (by omega)
  have hden : M ≤ S*Delta := (ceilDiv_le_iff_le_mul (by omega : 0 < S)).mp le_rfl
  have hb := NativeCyclicResources.cyclicRun_workBound ds S Delta hS hsm hDelta
    (by rw [hcard]; exact hden)
  change (paddedRun d a hd ha hpess S hS hSM).WorkBound _ at hb
  have hbits := CyclicResourceWidths.kernel_bits
    (q := IntegerAlgorithm.kernelModulus d a hd ha hpess) d a hd ha hpess
  change bitLength ds ≤ inputBits d a+5 at hbits
  have hmod := NumericSamplerResources.kernel_modulus_power d a hd ha hpess
  have hW := CyclicResourceWidths.padded_inputWidth ds (digitBits d+5) hmod
  have hI := digitBits_le_inputBits d a
  have hW' : DenseWholeCost.inputWidth (augmentedProgram ds (paddingHeight ds)) ≤
      9*(inputBits d a+10) := by omega
  have hH : paddingHeight ds ≤ 2*(inputBits d a+10) := by unfold paddingHeight liftLevels; omega
  have hsize : (M : ℝ) ≤ 16*(visible d a : ℝ) := by
    exact_mod_cast (kernelPopulation_small d a hd ha hpess).le
  have hscale := kernel_runtime_bound (visible d a : ℝ) (boxPopulation d : ℝ) (S : ℝ) (M : ℝ)
    (by positivity) (by exact_mod_cast (show 0 < S by omega)) (by positivity)
    (by exact_mod_cast hquarter) (by exact_mod_cast hbranch) hsize
  have hterm := KernelDenseResources.dense_scale M S Delta (by omega) hDelta hden
  have hscale' : (S : ℝ)+(Fintype.card (DenseAlgorithmCyclic.Original ds) : ℝ)/
      (S*Real.sqrt Delta) ≤ 1601*(Real.sqrt (boxPopulation d)/S) := by rw [hcard]; linarith
  have hf : (DenseHybridResources.factor (augmentedProgram ds (paddingHeight ds)) : ℝ) ≤
      68719476736000*(inputBits d a+10 : ℕ)^3 := by
    exact_mod_cast NativeCyclicResources.kernel_factor d a hd ha hpess
  have hw : (DenseWholeCost.inputWidth (augmentedProgram ds (paddingHeight ds)) : ℝ) ≤
      9*(inputBits d a+10 : ℕ) := by exact_mod_cast hW'
  have hh : (paddingHeight ds : ℝ) ≤ 2*(inputBits d a+10 : ℕ) := by exact_mod_cast hH
  apply Execution.workBound_mono _ hb
  calc
    _ ≤ (68719476736000*(inputBits d a+10 : ℕ)^3) *
      (4398046511104*(2*(inputBits d a+10 : ℕ))*(9*(inputBits d a+10 : ℕ))^6*
        (1601*(Real.sqrt (boxPopulation d)/S))) := by gcongr
    _ = _ := by ring

theorem run_work (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) (hquarter : S^4 ≤ boxPopulation d)
    (hbranch : visible d a*S ≤ H*boxPopulation d) :
    (run d a hd ha hpess S hS hSM).WorkBound
      ((workCoefficient : ℝ)*(inputBits d a+10 : ℕ)^10*(Real.sqrt (boxPopulation d)/S)) := by
  have hb := Execution.processed_workBound (paddedRun d a hd ha hpess S hS hSM)
    (decodePair d a hd ha hpess) (16*m+1) (16*m+1) _
    (paddedRun_work d a hd ha hpess S hS hSM hquarter hbranch) (decodePair_cost d a hd ha hpess)
  have he := Execution.prepend_workBound _ [] (setupUse d a hd ha hpess) _ hb
  change (run d a hd ha hpess S hS hSM).WorkBound _ at he
  have hc : ((setupUse d a hd ha hpess).work : ℝ) ≤ 4096*(inputBits d a+10 : ℕ)^3 := by
    exact_mod_cast NativeCyclicResources.kernel_construct d a hd ha hpess
  have hm : m ≤ inputBits d a := by unfold inputBits; omega
  have hdim : (16*m+1 : ℕ) ≤ 17*(inputBits d a+10)^10 := by
    have hp : inputBits d a+10 ≤ (inputBits d a+10)^10 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ inputBits d a+10 by omega) (show 1 ≤ 10 by decide)
    omega
  have h310 : (inputBits d a+10 : ℕ)^3 ≤ (inputBits d a+10)^10 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h310r : ((inputBits d a+10 : ℕ) : ℝ)^3 ≤ (inputBits d a+10 : ℕ)^10 := by exact_mod_cast h310
  have hdimr : ((16*m+1 : ℕ) : ℝ) ≤ 17*(inputBits d a+10 : ℕ)^10 := by exact_mod_cast hdim
  have hscale : (1 : ℝ) ≤ Real.sqrt (boxPopulation d)/S :=
    (show (1 : ℝ) ≤ S by exact_mod_cast hS).trans
      (table_absorbed _ _ (by positivity) (by exact_mod_cast (show 0 < S by omega))
        (by exact_mod_cast hquarter))
  have hmul := mul_le_mul_of_nonneg_left hscale
    (show (0 : ℝ) ≤ (inputBits d a+10 : ℕ)^10 by positivity)
  apply Execution.workBound_mono _ he
  unfold workCoefficient
  nlinarith only [hc, h310r, hdimr, hmul,
    (show (0 : ℝ) ≤ (inputBits d a+10 : ℕ)^10*(Real.sqrt (boxPopulation d)/S) by positivity)]

theorem run_space (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < kernelPopulation d a hd ha hpess) :
    (run d a hd ha hpess S hS hSM).SpaceBound
      (bitCoefficient*(inputBits d a+10)^3)
      (recordCoefficient*S*(inputBits d a+10)^6) := by
  let I := inputBits d a+10
  have hI : 1 ≤ I := by dsimp [I]; omega
  have hb := DenseHybridSpace.run_space (NativeCyclicResources.kernelProgram d a hd ha hpess)
    (2*S) (paddingExcess (digits d a hd ha hpess)
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S))
    (show 1 ≤ 2*S by omega) (DenseAlgorithmCyclic.padded_budget_lt _ S
      (by simpa only [digits, ModularProductSolver.cyclic_card, kernelPopulation] using hSM))
  change (paddedRun d a hd ha hpess S hS hSM).SpaceBound _ _ at hb
  have hbits := NativeCyclicResources.kernel_bits d a hd ha hpess
  have hrecords := NativeCyclicResources.kernel_records d a hd ha hpess S
  have hsetup := NativeCyclicResources.kernel_construct d a hd ha hpess
  have hm : m ≤ inputBits d a := by unfold inputBits; omega
  have hI6 : I ≤ I^6 := by simpa using Nat.pow_le_pow_right hI (show 1 ≤ 6 by decide)
  have h36 : I^3 ≤ I^6 := Nat.pow_le_pow_right hI (by decide)
  have hS6 : I^6 ≤ S*I^6 := Nat.le_mul_of_pos_left _ (by omega)
  have hcopy : 16*m+1 ≤ recordCoefficient*S*I^6 := by
    unfold recordCoefficient
    dsimp [I] at hI6 h36 hS6 ⊢
    nlinarith only [hm, hI6, hS6, (Nat.zero_le (S*(inputBits d a+10)^6))]
  have hrec : DenseHybridSpace.records (NativeCyclicResources.kernelProgram d a hd ha hpess) (2*S) ≤
      recordCoefficient*S*I^6 := by
    unfold recordCoefficient
    change _ ≤ 10^30*S*(inputBits d a+10)^6
    nlinarith only [hrecords, (Nat.zero_le (S*(inputBits d a+10)^6))]
  have hbit : DenseHybridSpace.bits (NativeCyclicResources.kernelProgram d a hd ha hpess) ≤
      bitCoefficient*I^3 := by
    unfold bitCoefficient
    change _ ≤ 10^20*(inputBits d a+10)^3
    nlinarith only [hbits, (Nat.zero_le ((inputBits d a+10)^3))]
  have hp := Execution.processed_space (paddedRun d a hd ha hpess S hS hSM)
    (decodePair d a hd ha hpess) _ _ (16*m+1) hb
  have hp' := Execution.space_mono _ hp hbit (max_le hrec hcopy)
  apply Execution.prepend_space _ [] (setupUse d a hd ha hpess) _ _ hp'
  constructor
  · exact Nat.zero_le _
  · change (ClassicalCyclicProgram.construct
        (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
        (IntegerAlgorithm.kernelDescription d a hd ha hpess)).2 ≤ _
    unfold recordCoefficient
    change _ ≤ 10^30*S*(inputBits d a+10)^6
    dsimp [I] at h36 hS6
    nlinarith only [hsetup, h36, hS6, (Nat.zero_le (S*(inputBits d a+10)^6))]

end PESS.NativeKernelDense
