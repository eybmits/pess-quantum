module

public import PESS.NativeKernelBranches
public import PESS.NativeKernelDense
public import PESS.NativeCoreExecution
public import PESS.ClassicalKernelRecovery
public import PESS.ClassicalKernelConstruction

@[expose] public section

/-!
# The complete implemented structural-kernel branch

Construct the ordered instance and its actual certified kernel, materialize
its descriptor, and compute the population and threshold.  The small finite
case is enumerated.  Otherwise execute the native numerical branch followed
on failure by the native cyclic dense branch.  Finally run the counted
kernel lifting formula and undo the captured permutation.
-/

namespace PESS.NativeKernelExecution

open CarryCore StabilityProfile StabilityFourier StabilityReductions StabilityOrdering
open NativeKernelData HybridExecution ClassicalCoordinates DenseBin DenseAlgorithmLaw
open MainResourceBounds StabilityDispatch StabilityBranchBudget

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {m : ℕ}
variable (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (ha : ∀j, 0 < a j)
variable (hpess : boxSpan d a+1 < boxPopulation d)

local instance : NeZero (modulus d a hd ha hpess) :=
  ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩

def construct := ClassicalKernelConstruction.construct (orderedD d a) (orderedA d a)
  (fun j => hd (ordering d a j)) (fun j => ha (ordering d a j))
  (by simpa only [span_permutation, population_permutation] using hpess)

theorem construct_value : (construct d a hd ha hpess).value = (kernel d a hd ha hpess).val :=
  ClassicalKernelConstruction.construct_value _ _ _ _ _

def fields := ClassicalKernelTransport.fields (orderedD d a) (orderedA d a)
  (fun j => le_trans (by decide) (hd (ordering d a j)))
  (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property

theorem fields_value : (fields d a hd ha hpess).value =
    ((description d a hd ha hpess).radix, (description d a hd ha hpess).weight) :=
  ClassicalKernelTransport.fields_value _ _ _ _ _

def population := ClassicalStructuralArithmetic.population (fields d a hd ha hpess).value.1

theorem population_value : (population d a hd ha hpess).value = kernelPopulation d a hd ha hpess := by
  rw [population, ClassicalStructuralArithmetic.population_value, fields_value]
  exact kernelDescription_population d a hd ha hpess

theorem population_cost : (population d a hd ha hpess).cost = 3*m := by
  rw [population, ClassicalStructuralArithmetic.population_cost]
  change 3*(description d a hd ha hpess).dimension = 3*m
  rw [NumericSamplerResources.kernel_dimension]

def threshold (S : ℕ) := ClassicalStructuralArithmetic.ceilDivide (population d a hd ha hpess).value S

theorem threshold_value (S : ℕ) : (threshold d a hd ha hpess S).value =
    ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S := by
  simp only [threshold, ClassicalStructuralArithmetic.ceilDivide_value, population_value,
    ModularBoxSchedule.threshold]

def startupUse (S : ℕ) : Usage where
  classicalOps := (ClassicalOrdering.ordering d a).cost+(NativeCoreExecution.orderedInputs d a).cost+
    (construct d a hd ha hpess).cost+(fields d a hd ha hpess).cost+
    (population d a hd ha hpess).cost+(threshold d a hd ha hpess S).cost+4
  retainedRecords := 1000*(m+1)^2

theorem startup_work (S : ℕ) : (startupUse d a hd ha hpess S).work ≤ 1000*(m+1)^2 := by
  have ho := ClassicalOrdering.ordering_cost d a
  have hc := ClassicalKernelConstruction.construct_cost (orderedD d a) (orderedA d a)
    (fun j => hd (ordering d a j)) (fun j => ha (ordering d a j))
    (by simpa only [span_permutation, population_permutation] using hpess)
  have hf := ClassicalKernelTransport.fields_cost (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (ordering d a j)))
    (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property
  change (construct d a hd ha hpess).cost ≤ _ at hc
  change (fields d a hd ha hpess).cost = _ at hf
  simp only [startupUse, Usage.work, Nat.add_zero, NativeCoreExecution.orderedInputs_cost,
    population_cost, threshold, ClassicalStructuralArithmetic.ceilDivide_cost]
  nlinarith only [ho, hc, hf]

noncomputable def body (S : ℕ) (hS : 1 ≤ S) :
    Execution (Option (Input d a hd ha hpess × Input d a hd ha hpess)) :=
  if hsmall : (population d a hd ha hpess).value ≤ S then NativeKernelBranches.enumerate d a hd ha hpess
  else
    (NativeKernelBranches.small d a hd ha hpess S hS (by
      rw [population_value] at hsmall
      rw [kernelDescription_population]
      omega)).followed
      (NativeKernelDense.run d a hd ha hpess S hS (by rw [population_value] at hsmall; omega))

theorem body_output (S : ℕ) (hS : 1 ≤ S) : (body d a hd ha hpess S hS).output =
    ModularProductSolver.solverLaw (q := modulus d a hd ha hpess) (description d a hd ha hpess) S hS := by
  by_cases hsmall : (population d a hd ha hpess).value ≤ S
  · have hc : Fintype.card (Input d a hd ha hpess) ≤ S := by
      simpa only [population_value, NativeKernelBranches.population_eq] using hsmall
    rw [body, dif_pos hsmall, ModularProductSolver.solverLaw, dif_pos hc]
    exact NativeKernelBranches.enumerate_output d a hd ha hpess
  · have hc : ¬Fintype.card (Input d a hd ha hpess) ≤ S := by
      simpa only [population_value, NativeKernelBranches.population_eq] using hsmall
    rw [body, dif_neg hsmall, ModularProductSolver.solverLaw, dif_neg hc,
      Execution.followed_output, NativeKernelBranches.small_output, NativeKernelDense.run_output,
      NativeKernelBranches.population_eq]

def recoverOption : Option (Input d a hd ha hpess × Input d a hd ha hpess) →
    Run (Option (DigitBox d × DigitBox d))
  | none => ⟨none, [.read, .compare]⟩
  | some pair =>
      let recovered := ClassicalKernelRecovery.recoverKernelRun d a hd ha hpess
        (ClassicalOrdering.ordering d a).value (ClassicalOrdering.ordering_correct d a) pair
      ⟨some recovered.value, [.read, .compare] ++ recovered.trace ++ [.write]⟩

theorem recoverOption_value (o : Option (Input d a hd ha hpess × Input d a hd ha hpess)) :
    (recoverOption d a hd ha hpess o).value = o.map (IntegerAlgorithm.recoverKernel d a hd ha hpess) := by
  cases o <;> simp only [recoverOption, ClassicalKernelRecovery.recoverKernelRun_value,
    Option.map_none, Option.map_some]

theorem recoverOption_cost (o : Option (Input d a hd ha hpess × Input d a hd ha hpess)) :
    (recoverOption d a hd ha hpess o).cost ≤ 66*m+14 := by
  cases o with
  | none => simp [recoverOption, Run.cost]
  | some pair =>
      have h := ClassicalKernelRecovery.recoverKernelRun_cost d a hd ha hpess
        (ClassicalOrdering.ordering d a).value (ClassicalOrdering.ordering_correct d a) pair
      simp only [recoverOption, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
      omega

noncomputable def run (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  (((body d a hd ha hpess S hS).processed (recoverOption d a hd ha hpess) (100*(m+1)^2)).retain
    (startupUse d a hd ha hpess S).retainedRecords).prepend [] (startupUse d a hd ha hpess S)

theorem run_output (S : ℕ) (hS : 1 ≤ S) : (run d a hd ha hpess S hS).output =
    IntegerAlgorithm.kernelLaw d a hd ha hpess S hS := by
  rw [run, Execution.prepend_output, Execution.retain_output, Execution.processed_output, body_output]
  simp only [recoverOption_value]
  rfl

end PESS.NativeKernelExecution
