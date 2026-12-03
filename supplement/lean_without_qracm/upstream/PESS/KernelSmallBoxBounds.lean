module

public import PESS.NativeSmallBoxExecution
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! The complete native small-box execution, including its actual setup,
has the claimed scale in the original positive-integer input. -/

namespace PESS.KernelSmallBoxBounds

open CarryCore CompactBoxSplit StabilityProfile StabilityFourier MainResourceBounds
open NumericSamplerResources NativeCompactCost KernelStructure StabilityBranchBudget
open StabilityDispatch
open QuantumUniformSolver NativeSmallBoxExecution

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus
  NativeLoaderExecution.builder RawLoaderProgram.alpha RawLoaderProgram.beta RawCoefficientProgram.padded

variable {m : ℕ}

theorem kernel_setup (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    let c := choose D.radix D.positive S hS hSM
    (ClassicalCompactChoice.chooseRun D.radix D.positive S hS hSM).cost+
      (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).2+1+
      10*(D.dimension+1) ≤ 1000*(inputBits d a+30)^3*S := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  let I := inputBits d a
  let W := I+30
  have hm := kernel_dimension d a hd ha hpess
  change D.dimension = m at hm
  have hmI : D.dimension+1 ≤ W := by rw [hm]; unfold W I inputBits; omega
  have hI := digitBits_le_inputBits d a
  have hpop := kernel_population_power d a hd ha hpess
  have hlogS : S.log2+1 ≤ W := by
    have ht := CoreResourceExecution.log2_le_of_le_power S (digitBits d+5) (hSM.le.trans hpop)
    dsimp only [W, I]
    omega
  have hn : place D.radix c.index*c.lowSize ≤ S := c.left_le
  have hlogn : (place D.radix c.index*c.lowSize).log2+1 ≤ W := by
    have ht := CoreResourceExecution.log2_le_of_le_power _ (digitBits d+5) (hn.trans (hSM.le.trans hpop))
    dsimp only [W, I]
    omega
  have hchoose := ClassicalCompactChoice.chooseRun_cost D.radix D.positive S hS hSM
  have hprep := CompactPreprocessing.prepare_cost D.radix weights c.index c.lowSize
  have hprepb : (CompactPreprocessing.prepareWithCost D.radix weights c.index c.lowSize).2 ≤
      200*W^3*S := by
    apply hprep.trans
    calc
      _ ≤ 200*W^2*W*S := by gcongr
      _ = _ := by ring
  have hpow : (D.dimension+1)^2 ≤ W^2 := Nat.pow_le_pow_left hmI 2
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W^2 := Nat.le_pow (by decide)
  have hW3 : W^2 ≤ W^3 := Nat.pow_le_pow_right hW (by decide)
  have hS3 : W^3 ≤ W^3*S := by simpa using Nat.mul_le_mul_left (W^3) hS
  change _ ≤ 1000*W^3*S
  nlinarith

theorem kernel_workBudget (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (hquarter : S^4 ≤ boxPopulation d) (hbranch : visible d a*S ≤ H*boxPopulation d)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (workBudget D.radix weights D.positive S hS hSM
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) : ℝ) ≤
      (10^60 : ℝ)*(inputBits d a+30 : ℕ)^16*(Real.sqrt (boxPopulation d)/S) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
  let table := chosenTable D.radix weights D.positive S hS hSM
  let Delta := ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S
  let I := inputBits d a
  have hsetup := kernel_setup d a hd ha hpess S hS hSM weights
  have hschedule := NativeSmallBudget.kernel_scheduleWork d a hd ha hpess S hS hSM hquarter hbranch weights
  have hnat : workBudget D.radix weights D.positive S hS hSM Delta ≤
      NativeSmallExecution.scheduleWork D.radix weights c.index c.lowSize table (guessSchedule Delta)+
        1000*(I+30)^3*S := by
    unfold workBudget
    dsimp only
    dsimp only [D, c, table, Delta, I] at hsetup ⊢
    omega
  have hreal : (workBudget D.radix weights D.positive S hS hSM Delta : ℝ) ≤
      (NativeSmallExecution.scheduleWork D.radix weights c.index c.lowSize table (guessSchedule Delta) : ℝ)+
        1000*(I+30 : ℕ)^3*S := by exact_mod_cast hnat
  have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have htable := table_absorbed (boxPopulation d : ℝ) S (Nat.cast_nonneg _) hSr
    (by exact_mod_cast hquarter)
  have hpoly : ((I+30 : ℕ) : ℝ)^3 ≤ ((I+30 : ℕ) : ℝ)^16 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ I+30 by omega)) (by decide)
  have hprepr : (1000 : ℝ)*(I+30 : ℕ)^3*S ≤
      1000*(I+30 : ℕ)^16*(Real.sqrt (boxPopulation d)/S) := by gcongr
  have hsum := hreal.trans (add_le_add hschedule hprepr)
  apply hsum.trans
  have hn : (0 : ℝ) ≤ ((I+30 : ℕ) : ℝ)^16*(Real.sqrt (boxPopulation d)/S) := by positivity
  dsimp only [I]
  nlinarith

theorem kernel_small_workBound (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (hquarter : S^4 ≤ boxPopulation d) (hbranch : visible d a*S ≤ H*boxPopulation d)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (small D.radix weights D.positive S hS hSM
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)).WorkBound
      ((10^60 : ℝ)*(inputBits d a+30 : ℕ)^16*(Real.sqrt (boxPopulation d)/S)) := by
  dsimp only
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  exact HybridExecution.Execution.workBound_mono _ (small_workBound _ _ _ _ _ _ _)
    (kernel_workBudget d a hd ha hpess S hS hSM hquarter hbranch weights)

end PESS.KernelSmallBoxBounds
