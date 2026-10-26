module

public import PESS.NativeKernelExecution
public import PESS.ResourceEnvelope
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Original-input work and live-space certificates for the full native
kernel branch, with its actual preprocessing and final witness recovery. -/

namespace PESS.NativeKernelResources

open CarryCore StabilityProfile StabilityFourier StabilityDispatch StabilityBranchBudget
open MainResourceBounds NativeKernelData NativeKernelExecution HybridExecution ResourceEnvelope

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {m : ℕ}
variable (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
variable (hpess : boxSpan d a+1 < boxPopulation d)

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus

theorem body_work (S : ℕ) (hS : 1 ≤ S) (hquarter : S^4 ≤ boxPopulation d)
    (hbranch : visible d a*S ≤ H*boxPopulation d) :
    (body d a hd ha hpess S hS).WorkBound
      ((10^63 : ℝ)*(inputBits d a+30 : ℕ)^20*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  let T := Real.sqrt (boxPopulation d)/(S : ℝ)
  have hT : 0 ≤ T := by positivity
  unfold body
  split_ifs with hs
  · have hsmall : Fintype.card (Input d a hd ha hpess) ≤ S := by
      rw [population_value] at hs
      exact hs
    apply Execution.workBound_mono _ (NativeKernelBranches.enumerate_workBound d a hd ha hpess S hS hsmall hquarter)
    convert (real_monomial_time 10000 (10^63) (I+30) (I+30) 3 20 T hT
      (by decide) le_rfl (by omega) (by decide)) using 1 <;> norm_num [I, T]
  · have hSM : S < kernelPopulation d a hd ha hpess := by rw [population_value] at hs; omega
    have hsmall := NativeKernelBranches.small_workBound d a hd ha hpess S hS
      (by rw [kernelDescription_population]; exact hSM) hquarter hbranch
    have hdense := NativeKernelDense.run_work d a hd ha hpess S hS hSM hquarter hbranch
    have hb := Execution.followed_workBound _ _ _ _ (by positivity) hsmall hdense
    apply Execution.workBound_mono _ hb
    have h₁ := real_monomial_time (10^61) (10^62) (I+30) (I+30) 16 20 T hT
      (by decide) le_rfl (by omega) (by decide)
    have h₂ := real_monomial_time (10^40) (10^62) (I+10) (I+30) 10 20 T hT
      (by decide) (by omega) (by omega) (by decide)
    change _ ≤ (10^63 : ℝ)*(I+30 : ℕ)^20*T
    have hbase : (0 : ℝ) ≤ (I+30 : ℕ)^20*T := by positivity
    simp only [NativeKernelDense.workCoefficient, Nat.cast_pow, Nat.cast_ofNat] at h₁ h₂ ⊢
    dsimp only [I, T] at h₁ h₂ hbase ⊢
    linarith only [h₁, h₂, hbase]

theorem run_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S^4 ≤ boxPopulation d)
    (hbranch : visible d a*S ≤ H*boxPopulation d) :
    (run d a hd ha hpess S hS).WorkBound
      ((10^70 : ℝ)*(inputBits d a+30 : ℕ)^20*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  let T := Real.sqrt (boxPopulation d)/(S : ℝ)
  have hT : 1 ≤ T :=
    (show (1 : ℝ) ≤ S by exact_mod_cast hS).trans
      (table_absorbed (boxPopulation d) S (Nat.cast_nonneg _)
        (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hquarter))
  have hb := body_work d a hd ha hpess S hS hquarter hbranch
  have hp := Execution.processed_workBound _ (recoverOption d a hd ha hpess) (100*(m+1)^2) (66*m+14) _ hb
    (recoverOption_cost d a hd ha hpess)
  have hr : (((body d a hd ha hpess S hS).processed (recoverOption d a hd ha hpess)
      (100*(m+1)^2)).retain (startupUse d a hd ha hpess S).retainedRecords).WorkBound
      ((10^63 : ℝ)*(inputBits d a+30 : ℕ)^20*(Real.sqrt (boxPopulation d)/S)+(66*m+14 : ℕ)) := hp
  have hall := Execution.prepend_workBound _ [] (startupUse d a hd ha hpess S) _ hr
  apply Execution.workBound_mono _ hall
  have hm : m+1 ≤ I+30 := by unfold I inputBits; omega
  have hstartup := (startup_work d a hd ha hpess S).trans
    (nat_monomial 1000 (10^65) (m+1) (I+30) 2 20 (by decide) hm (by omega) (by decide))
  have hrec : 66*m+14 ≤ (10^65)*(I+30)^20 :=
    (show 66*m+14 ≤ 1000*(m+1) by omega).trans
      (by simpa only [pow_one] using
        (nat_monomial 1000 (10^65) (m+1) (I+30) 1 20
          (by decide) hm (by omega) (by decide)))
  have hs : ((startupUse d a hd ha hpess S).work : ℝ) ≤ (10^65 : ℝ)*(I+30 : ℕ)^20 := by exact_mod_cast hstartup
  have hc : ((66*m+14 : ℕ) : ℝ) ≤ (10^65 : ℝ)*(I+30 : ℕ)^20 := by exact_mod_cast hrec
  have hscale : (10^65 : ℝ)*(I+30 : ℕ)^20 ≤ (10^65 : ℝ)*(I+30 : ℕ)^20*T :=
    le_mul_of_one_le_right (by positivity) hT
  change _ ≤ (10^70 : ℝ)*(I+30 : ℕ)^20*T
  have hbase : (0 : ℝ) ≤ (I+30 : ℕ)^20*T := by positivity
  dsimp only [I, T] at hs hc hscale hbase ⊢
  linarith only [hs, hc, hscale, hbase]

def bits : ℕ := 10^60*(inputBits d a+30)^20
def records (S : ℕ) : ℕ := 10^70*S*(inputBits d a+30)^20

theorem body_space (S : ℕ) (hS : 1 ≤ S) : (body d a hd ha hpess S hS).SpaceBound
    (bits d a) (10^60*S*(inputBits d a+30)^20) := by
  let I := inputBits d a
  have hbase : 1 ≤ I+30 := by omega
  unfold body
  split_ifs with hs
  · apply Execution.space_mono _ (NativeKernelBranches.enumerate_space d a hd ha hpess S hS
      (by rw [population_value] at hs; exact hs)) (Nat.zero_le _)
    exact nat_monomial_records 200 (10^60) (I+30) (I+30) 2 20 S (by decide) le_rfl hbase (by decide)
  · have hSM : S < kernelPopulation d a hd ha hpess := by rw [population_value] at hs; omega
    apply Execution.followed_space
    · apply Execution.space_mono _ (NativeKernelBranches.small_space d a hd ha hpess S hS
        (by rw [kernelDescription_population]; exact hSM))
      · exact nat_monomial (10^20*12^15) (10^60) (I+30) (I+30) 15 20 (by decide) le_rfl hbase (by decide)
      · exact nat_monomial_records 10000 (10^60) (I+30) (I+30) 2 20 S (by decide) le_rfl hbase (by decide)
    · apply Execution.space_mono _ (NativeKernelDense.run_space d a hd ha hpess S hS hSM)
      · exact nat_monomial (10^20) (10^60) (I+10) (I+30) 3 20 (by decide) (by omega) hbase (by decide)
      · exact nat_monomial_records (10^30) (10^60) (I+10) (I+30) 6 20 S (by decide) (by omega) hbase (by decide)

theorem run_space (S : ℕ) (hS : 1 ≤ S) :
    (run d a hd ha hpess S hS).SpaceBound (bits d a) (records d a S) := by
  let I := inputBits d a
  have hb := body_space d a hd ha hpess S hS
  have hp := Execution.processed_space _ (recoverOption d a hd ha hpess) _ _ (100*(m+1)^2) hb
  have hm : m+1 ≤ I+30 := by unfold I inputBits; omega
  have hm20 : (m+1)^2 ≤ (I+30)^20 :=
    (Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hS20 := Nat.mul_le_mul_right ((I+30)^20) hS
  have hmax : max (10^60*S*(I+30)^20) (100*(m+1)^2) ≤ 10^61*S*(I+30)^20 := by
    apply max_le <;> nlinarith only [hm20, hS20]
  have hp' := Execution.space_mono _ hp le_rfl hmax
  have hr := Execution.retain_space _ (startupUse d a hd ha hpess S).retainedRecords _ _ hp'
  unfold run
  apply Execution.prepend_space
  · apply Execution.space_mono _ hr le_rfl
    change 1000*(m+1)^2+10^61*S*(I+30)^20 ≤ 10^70*S*(I+30)^20
    nlinarith only [hm20, hS20]
  · exact ⟨Nat.zero_le _, by
      change 1000*(m+1)^2 ≤ 10^70*S*(I+30)^20
      nlinarith only [hm20, hS20]⟩

end PESS.NativeKernelResources
