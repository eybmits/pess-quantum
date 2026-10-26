module

public import PESS.NativeKernelResources
public import PESS.NativeCoreResources
public import PESS.NativeCoreSpace
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Original-input end-to-end theorem in the hybrid arithmetic/read model

One finite adaptive execution computes the structural branch, constructs
its actual kernel or core family, executes the implemented quantum search
and numerical source circuits, and recovers a collision in the original
positive-integer instance.  The same history carries the output law, total
classical-arithmetic/native-event/coherent-read work, peak active quantum
bits, and retained classical-record bounds.

Coherent reads of a fixed classical table and literal fixed-angle rotations
are the model's permitted primitives.  This is not a Clifford+T synthesis,
physical QRAM, fault-tolerant overhead, or Lean-runtime complexity theorem.
-/

namespace PESS.NativeIntegerExecution

open CarryCore StabilityProfile StabilityFourier StabilityDispatch StabilityBranchBudget
open MainResourceBounds HybridExecution ClassicalCoordinates DenseBin DenseAlgorithmLaw
open ResourceEnvelope

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {m : ℕ}

def branch (d a : Fin m → ℕ) (S : ℕ) : Run Bool :=
  let permutation := ClassicalOrdering.ordering d a
  let ordered := NativeCoreExecution.orderedInputs d a
  let deviation := ClassicalStructuralArithmetic.deviation ordered.value.1 ordered.value.2
  let population := ClassicalStructuralArithmetic.population d
  ⟨decide (deviation.value.toNat*S ≤ H*population.value),
    permutation.trace ++ ordered.trace ++ deviation.trace ++ population.trace ++
      [.read, .read, .multiply, .multiply, .compare, .write]⟩

theorem branch_value (d a : Fin m → ℕ) (S : ℕ) :
    (branch d a S).value = decide (visible d a*S ≤ H*boxPopulation d) := by
  simp only [branch, NativeCoreExecution.orderedInputs_value,
    ClassicalStructuralArithmetic.deviation_value, ClassicalStructuralArithmetic.population_value,
    visible]
  rfl

theorem branch_cost (d a : Fin m → ℕ) (S : ℕ) :
    (branch d a S).cost ≤ 256*(m+1)^2 := by
  have ho := ClassicalOrdering.ordering_cost d a
  have hi := NativeCoreExecution.orderedInputs_cost d a
  have hd := ClassicalStructuralArithmetic.deviation_cost
    (NativeCoreExecution.orderedInputs d a).value.1 (NativeCoreExecution.orderedInputs d a).value.2
  have hp := ClassicalStructuralArithmetic.population_cost d
  simp only [branch, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  nlinarith only [ho, hi, hd, hp]

variable (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
variable (hpess : boxSpan d a+1 < boxPopulation d)

noncomputable def dispatch (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  if (branch d a S).value then NativeKernelExecution.run d a hd ha hpess S hS
  else NativeCoreExecution.run d a hd ha hpess S hS

def branchUse (S : ℕ) : Usage where
  classicalOps := (branch d a S).cost
  retainedRecords := 500*(m+1)^2

noncomputable def run (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  ((dispatch d a hd ha hpess S hS).retain (branchUse d a S).retainedRecords).prepend [] (branchUse d a S)

theorem run_output (S : ℕ) (hS : 1 ≤ S) :
    (run d a hd ha hpess S hS).output = IntegerAlgorithm.solverLaw d a hd ha hpess S hS := by
  rw [run, Execution.prepend_output, Execution.retain_output]
  unfold dispatch IntegerAlgorithm.solverLaw
  simp only [branch_value, decide_eq_true_eq]
  split_ifs
  · exact NativeKernelExecution.run_output d a hd ha hpess S hS
  · exact NativeCoreExecution.run_output d a hd ha hpess S hS

theorem run_correct (S : ℕ) (hS : 1 ≤ S) :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ IntegerCoreSchedule.originalKey d a xy.1 =
      IntegerCoreSchedule.originalKey d a xy.2) →
      (run d a hd ha hpess S hS).output.weight (some xy) = 0) ∧
    (2 : ℝ)/3 ≤ success (run d a hd ha hpess S hS).output := by
  rw [run_output]
  exact IntegerAlgorithm.solverLaw_correct d a hd ha hpess S hS

theorem dispatch_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S^4 ≤ boxPopulation d) :
    (dispatch d a hd ha hpess S hS).WorkBound
      ((10^90 : ℝ)*(inputBits d a+100 : ℕ)^40*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  let T := Real.sqrt (boxPopulation d)/(S : ℝ)
  have hT : 0 ≤ T := by positivity
  unfold dispatch
  simp only [branch_value, decide_eq_true_eq]
  split_ifs with hbranch
  · apply Execution.workBound_mono _ (NativeKernelResources.run_workBound d a hd ha hpess S hS hquarter hbranch)
    convert (real_monomial_time (10^70) (10^90) (I+30) (I+100) 20 40 T hT
      (by decide) (by omega) (by omega) (by decide)) using 1 <;> norm_num [I, T]
  · apply Execution.workBound_mono _ (NativeCoreResources.run_workBound d a hd ha hpess S hS hquarter (by omega))
    convert (real_monomial_time (2^120) (10^90) (I+10) (I+100) 20 40 T hT
      (by decide) (by omega) (by omega) (by decide)) using 1 <;>
      norm_num [I, T, NativeCoreResources.coefficient]

theorem run_workBound (S : ℕ) (hS : 1 ≤ S) (hquarter : S^4 ≤ boxPopulation d) :
    (run d a hd ha hpess S hS).WorkBound
      ((10^100 : ℝ)*(inputBits d a+100 : ℕ)^40*(Real.sqrt (boxPopulation d)/S)) := by
  let I := inputBits d a
  let T := Real.sqrt (boxPopulation d)/(S : ℝ)
  have hT : 1 ≤ T :=
    (show (1 : ℝ) ≤ S by exact_mod_cast hS).trans
      (table_absorbed (boxPopulation d) S (Nat.cast_nonneg _)
        (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hquarter))
  have hd' := dispatch_workBound d a hd ha hpess S hS hquarter
  have hr : ((dispatch d a hd ha hpess S hS).retain (branchUse d a S).retainedRecords).WorkBound
      ((10^90 : ℝ)*(inputBits d a+100 : ℕ)^40*(Real.sqrt (boxPopulation d)/S)) := hd'
  have hp := Execution.prepend_workBound _ [] (branchUse d a S) _ hr
  apply Execution.workBound_mono _ hp
  have hm : m+1 ≤ I+100 := by unfold I inputBits; omega
  have hs := (branch_cost d a S).trans (nat_monomial 256 (10^90) (m+1) (I+100) 2 40
    (by decide) hm (by omega) (by decide))
  have hs' : ((branch d a S).cost : ℝ) ≤ (10^90 : ℝ)*(I+100 : ℕ)^40 := by exact_mod_cast hs
  have hscale : (10^90 : ℝ)*(I+100 : ℕ)^40 ≤ (10^90 : ℝ)*(I+100 : ℕ)^40*T :=
    le_mul_of_one_le_right (by positivity) hT
  have hbase : (0 : ℝ) ≤ (I+100 : ℕ)^40*T := by positivity
  change ((branch d a S).cost : ℝ)+(10^90 : ℝ)*(I+100 : ℕ)^40*T ≤ (10^100 : ℝ)*(I+100 : ℕ)^40*T
  linarith only [hs', hscale, hbase]

theorem dispatch_space (S : ℕ) (hS : 1 ≤ S) :
    (dispatch d a hd ha hpess S hS).SpaceBound
      (10^80*(inputBits d a+100)^40) (10^90*S*(inputBits d a+100)^40) := by
  let I := inputBits d a
  unfold dispatch
  split
  · apply Execution.space_mono _ (NativeKernelResources.run_space d a hd ha hpess S hS)
    · exact nat_monomial (10^60) (10^80) (I+30) (I+100) 20 40 (by decide) (by omega) (by omega) (by decide)
    · exact nat_monomial_records (10^70) (10^90) (I+30) (I+100) 20 40 S (by decide) (by omega) (by omega) (by decide)
  · apply Execution.space_mono _ (NativeCoreSpace.run_space d a hd ha hpess S hS)
    · exact nat_monomial (2^50) (10^80) (I+10) (I+100) 6 40 (by decide) (by omega) (by omega) (by decide)
    · exact nat_monomial_records (2^80) (10^90) (I+10) (I+100) 12 40 S (by decide) (by omega) (by omega) (by decide)

theorem run_space (S : ℕ) (hS : 1 ≤ S) : (run d a hd ha hpess S hS).SpaceBound
    (10^80*(inputBits d a+100)^40) (10^100*S*(inputBits d a+100)^40) := by
  let I := inputBits d a
  have hd' := dispatch_space d a hd ha hpess S hS
  have hr := Execution.retain_space _ (branchUse d a S).retainedRecords _ _ hd'
  have hm : m+1 ≤ I+100 := by unfold I inputBits; omega
  have hm40 : (m+1)^2 ≤ (I+100)^40 :=
    (Nat.pow_le_pow_left hm 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hS40 := Nat.mul_le_mul_right ((I+100)^40) hS
  unfold run
  apply Execution.prepend_space
  · apply Execution.space_mono _ hr le_rfl
    change 500*(m+1)^2+10^90*S*(I+100)^40 ≤ 10^100*S*(I+100)^40
    nlinarith only [hm40, hS40]
  · exact ⟨Nat.zero_le _, by
      change 500*(m+1)^2 ≤ 10^100*S*(I+100)^40
      nlinarith only [hm40, hS40]⟩

/-- One implementation, one output distribution and one executed resource
ledger.  No quantum oracle efficiency, dense-core index, hidden excess,
precision-efficiency or structural-construction efficiency is a premise. -/
theorem end_to_end (S : ℕ) (hS : 1 ≤ S) (hquarter : S^4 ≤ boxPopulation d) :
    let E := run d a hd ha hpess S hS
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ IntegerCoreSchedule.originalKey d a xy.1 =
      IntegerCoreSchedule.originalKey d a xy.2) → E.output.weight (some xy) = 0) ∧
    (2 : ℝ)/3 ≤ success E.output ∧
    E.WorkBound ((10^100 : ℝ)*(inputBits d a+100 : ℕ)^40*(Real.sqrt (boxPopulation d)/S)) ∧
    E.SpaceBound (10^80*(inputBits d a+100)^40) (10^100*S*(inputBits d a+100)^40) :=
  ⟨(run_correct d a hd ha hpess S hS).1, (run_correct d a hd ha hpess S hS).2,
    run_workBound d a hd ha hpess S hS hquarter, run_space d a hd ha hpess S hS⟩

end PESS.NativeIntegerExecution
