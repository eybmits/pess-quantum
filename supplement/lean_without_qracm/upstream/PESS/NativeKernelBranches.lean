module

public import PESS.NativeKernelData
public import PESS.KernelSmallBoxBounds
public import PESS.NativeSmallBoxSpace
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! The actual exhaustive and numerical branches return typed kernel
witnesses, with all coordinate transport and coefficient reduction charged. -/

namespace PESS.NativeKernelBranches

open CarryCore StabilityProfile StabilityFourier StabilityDispatch StabilityBranchBudget
open MainResourceBounds NumericSamplerResources NativeKernelData HybridExecution
open DenseBin DenseAlgorithmLaw CoreProductEncoding

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {m : ℕ}
variable (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
variable (hpess : boxSpan d a+1 < boxPopulation d)

local instance : NeZero (modulus d a hd ha hpess) :=
  ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩

theorem population_eq : kernelPopulation d a hd ha hpess = Fintype.card (Input d a hd ha hpess) := by
  rw [← kernelDescription_population]
  exact ModularProductSolver.population (description d a hd ha hpess)

def enumerationRecords : ℕ :=
  8*(m+1)*Fintype.card (Input d a hd ha hpess)+100*(m+1)^2

noncomputable def enumerate : Execution (Option (Input d a hd ha hpess × Input d a hd ha hpess)) :=
  ClassicalEnumeration.run (description d a hd ha hpess) (decode d a hd ha hpess)
    (key d a hd ha hpess) (enumerationRecords d a hd ha hpess)

theorem enumerate_output : (enumerate d a hd ha hpess).output =
    ModularProductSolver.enumerate (q := modulus d a hd ha hpess) (description d a hd ha hpess) := by
  exact ClassicalEnumeration.run_output _ _ _ (decode_value d a hd ha hpess) _
    (key_value d a hd ha hpess) _

private theorem enum_arithmetic (dim m L M I S : ℕ) (hdim : dim=m)
    (hm : m+1 ≤ I+30) (hL : L+1 ≤ I+30) (hM : M ≤ S) :
    (10*(dim+1)^2+2*m+1+(2*(12*m+3)+1)*7*(L+1))*M ≤ 10000*(I+30)^3*S := by
  subst dim
  have hp := Nat.pow_le_pow_left hm 2
  have hk : 2*(12*m+3)+1 ≤ 25*(I+30) := by omega
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_right 7 hk) hL
  have hw : I+30 ≤ (I+30)^2 := Nat.le_pow (by decide)
  have hs : 10*(m+1)^2+2*m+1+(2*(12*m+3)+1)*7*(L+1) ≤ 200*(I+30)^2 := by
    nlinarith only [hp, ht, hw, hm]
  have htot := Nat.mul_le_mul hs hM
  have hpow : (I+30)^2 ≤ (I+30)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have htot' := Nat.mul_le_mul_right S hpow
  nlinarith only [htot, htot']

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus

theorem enumerate_workBound (S : ℕ) (hS : 1 ≤ S)
    (hsmall : Fintype.card (Input d a hd ha hpess) ≤ S) (hquarter : S^4 ≤ boxPopulation d) :
    (enumerate d a hd ha hpess).WorkBound
      ((10000 : ℝ)*(inputBits d a+30 : ℕ)^3*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  have hm : m+1 ≤ I+30 := by unfold I inputBits; omega
  have hdim : (description d a hd ha hpess).dimension = m := kernel_dimension d a hd ha hpess
  have hM : Fintype.card (Input d a hd ha hpess) ≤ 2^(digitBits d+5) := by
    rw [← ModularProductSolver.population (description d a hd ha hpess)]
    exact NativeCompactCost.kernel_population_power d a hd ha hpess
  have hlog := CoreResourceExecution.log2_le_of_le_power _ _ hM
  have hI := digitBits_le_inputBits d a
  have hL : (Fintype.card (Input d a hd ha hpess)).log2+1 ≤ I+30 := by
    dsimp only [I]
    omega
  have hn := enum_arithmetic _ _ _ _ _ _ hdim hm hL hsmall
  have hb := ClassicalEnumeration.run_workBound (description d a hd ha hpess)
    (decode d a hd ha hpess) (key d a hd ha hpess) (decode_value d a hd ha hpess)
    (2*m) (12*m+3) (enumerationRecords d a hd ha hpess)
    (fun x => (decode_cost d a hd ha hpess x).le) (fun x => (key_cost d a hd ha hpess x).le)
  apply Execution.workBound_mono _ hb
  have ht := table_absorbed (boxPopulation d : ℝ) S (Nat.cast_nonneg _)
    (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hquarter)
  calc
    _ ≤ (10000 : ℝ)*(I+30 : ℕ)^3*S := by exact_mod_cast hn
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem enumerate_space (S : ℕ) (hS : 1 ≤ S)
    (hsmall : Fintype.card (Input d a hd ha hpess) ≤ S) :
    (enumerate d a hd ha hpess).SpaceBound 0 (200*S*(inputBits d a+30)^2) := by
  have hr := ClassicalEnumeration.run_space (description d a hd ha hpess)
    (decode d a hd ha hpess) (key d a hd ha hpess) (enumerationRecords d a hd ha hpess)
  apply Execution.space_mono _ hr le_rfl
  have hm : m+1 ≤ inputBits d a+30 := by unfold inputBits; omega
  have hp := Nat.pow_le_pow_left hm 2
  have hW : inputBits d a+30 ≤ (inputBits d a+30)^2 := Nat.le_pow (by decide)
  have ht := Nat.mul_le_mul hm hsmall
  have hS' := Nat.mul_le_mul_right ((inputBits d a+30)^2) hS
  have hSW := Nat.mul_le_mul_left S hW
  unfold enumerationRecords
  nlinarith only [hp, ht, hS', hSW]

noncomputable def small (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (description d a hd ha hpess).radix) :
    Execution (Option (Input d a hd ha hpess × Input d a hd ha hpess)) :=
  ((NativeSmallBoxExecution.small (description d a hd ha hpess).radix (weights d a hd ha hpess).value
    (description d a hd ha hpess).positive S hS hSM
    (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)).processed
      (decodePair d a hd ha hpess) (100*(m+1)^2)).prepend []
        { classicalOps := (weights d a hd ha hpess).cost, retainedRecords := 3*m }

theorem small_output (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (description d a hd ha hpess).radix) :
    (small d a hd ha hpess S hS hSM).output =
      ModularProductSolver.small (q := modulus d a hd ha hpess) (description d a hd ha hpess)
        S (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) hS
          (by rwa [← ModularProductSolver.population (description d a hd ha hpess)]) := by
  rw [small, Execution.prepend_output, Execution.processed_output, NativeSmallBoxExecution.small_output,
    NativeCompactSchedule.smallLaw_correct]
  simp only [decodePair_value, weights_value]
  rfl

theorem small_workBound (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (description d a hd ha hpess).radix)
    (hquarter : S^4 ≤ boxPopulation d) (hbranch : visible d a*S ≤ H*boxPopulation d) :
    (small d a hd ha hpess S hS hSM).WorkBound
      ((10^61 : ℝ)*(inputBits d a+30 : ℕ)^16*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  let T := Real.sqrt (boxPopulation d)/(S : ℝ)
  have hs := KernelSmallBoxBounds.kernel_small_workBound d a hd ha hpess S hS hSM hquarter hbranch
    (weights d a hd ha hpess).value
  have hp := Execution.processed_workBound _ (decodePair d a hd ha hpess) (100*(m+1)^2) (4*m+4) _ hs
    (decodePair_cost d a hd ha hpess)
  have hb := Execution.prepend_workBound _ []
    ({ classicalOps := (weights d a hd ha hpess).cost, retainedRecords := 3*m } : Usage) _ hp
  apply Execution.workBound_mono _ hb
  change ((weights d a hd ha hpess).cost : ℝ)+
    ((10^60 : ℝ)*(I+30 : ℕ)^16*T+(4*m+4 : ℕ)) ≤ (10^61 : ℝ)*(I+30 : ℕ)^16*T
  rw [weights_cost]
  have ht : (1 : ℝ) ≤ T := by
    exact (show (1 : ℝ) ≤ S by exact_mod_cast hS).trans
      (table_absorbed (boxPopulation d) S (Nat.cast_nonneg _)
        (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hquarter))
  have hm : (m : ℝ)+1 ≤ (I+30 : ℕ) := by exact_mod_cast (show m+1 ≤ I+30 by unfold I inputBits; omega)
  have hpow : ((I+30 : ℕ) : ℝ) ≤ ((I+30 : ℕ) : ℝ)^16 := by
    exact_mod_cast (show I+30 ≤ (I+30)^16 from Nat.le_pow (by decide))
  have hpT : ((I+30 : ℕ) : ℝ)^16 ≤ ((I+30 : ℕ) : ℝ)^16*T := by nlinarith only [ht, pow_nonneg (show (0 : ℝ) ≤ (I+30 : ℕ) by positivity) 16]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hm hpow hpT ⊢
  nlinarith only [hm, hpow, hpT]

theorem small_space (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (description d a hd ha hpess).radix) :
    (small d a hd ha hpess S hS hSM).SpaceBound
      (NativeSamplerSpace.inputPolynomial (inputBits d a)) (10000*S*(inputBits d a+30)^2) := by
  have hs := KernelSmallBoxSpace.kernel_small_space d a hd ha hpess S hS hSM (weights d a hd ha hpess).value
  have hp := Execution.processed_space _ (decodePair d a hd ha hpess) _ _ (100*(m+1)^2) hs
  have hm : m+1 ≤ inputBits d a+30 := by unfold inputBits; omega
  have hm2 := Nat.pow_le_pow_left hm 2
  have hSP := Nat.mul_le_mul_right ((inputBits d a+30)^2) hS
  have hW : inputBits d a+30 ≤ (inputBits d a+30)^2 := Nat.le_pow (by decide)
  apply Execution.prepend_space
  · apply Execution.space_mono _ hp le_rfl
    apply max_le <;> nlinarith only [hm2, hSP]
  · exact ⟨Nat.zero_le _, by nlinarith only [hm, hSP, hW]⟩

end PESS.NativeKernelBranches
