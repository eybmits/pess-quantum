module

public import PESS.NativeCoreCandidate
public import PESS.ClassicalCoreConstruction
public import PESS.ClassicalFamilyRecovery
public import PESS.DenseHybridSpace

@[expose] public section

/-!
# The executed adjacent-core branch

Every generated core is attempted in the actual finite tag order, stopping
at the first returned collision.  Each candidate uses concrete enumeration
or the native/read dense backend.  Descriptor creation, permutation tables,
tag filtering, and both measured witness transports are charged on the same
histories.  Workspace is reused between candidates.
-/

namespace PESS.NativeCoreExecution

open scoped BigOperators
open CarryCore CoreProductEncoding CoreFamilyUniform ClassicalCoordinates HybridExecution
open StabilityFourier StabilityProfile StabilityReductions StabilityDispatch StabilityBranchBudget
open MainResourceBounds DenseBin DenseAlgorithmLaw AlgorithmComposition

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section GenericSchedule

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def scheduleRun : List (Execution (Option X)) → Execution (Option X)
  | [] => Execution.atom QuantumUniformSolver.failLaw [] Usage.empty
  | e :: es => e.followed (scheduleRun es)

theorem scheduleRun_output (es : List (Execution (Option X))) :
    (scheduleRun es).output = schedule (es.map Execution.output) := by
  induction es with
  | nil => exact Execution.atom_output _ _ _
  | cons e es ih => simp only [scheduleRun, Execution.followed_output, List.map_cons, schedule, ih]

theorem scheduleRun_workBound (es : List (Execution (Option X))) (b : ℝ) (hb : 0 ≤ b)
    (hall : ∀e ∈ es, e.WorkBound b) : (scheduleRun es).WorkBound (es.length * b) := by
  induction es with
  | nil => intro h; simp [scheduleRun, Execution.atom, Usage.work_empty]
  | cons e es ih =>
      have ht := ih (fun x hx => hall x (by simp [hx]))
      have he := hall e (by simp)
      have h := Execution.followed_workBound e (scheduleRun es) b (es.length * b) (by positivity) he ht
      simpa only [scheduleRun, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using h

theorem scheduleRun_space (es : List (Execution (Option X))) (bits records : ℕ)
    (hall : ∀e ∈ es, e.SpaceBound bits records) : (scheduleRun es).SpaceBound bits records := by
  induction es with
  | nil => exact fun _ => Usage.empty_space _ _
  | cons e es ih =>
      exact Execution.followed_space _ _ _ _ (hall e (by simp))
        (ih (fun x hx => hall x (by simp [hx])))

end GenericSchedule

variable {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j)
variable (ha : ∀j, 0 < a j) (hpess : boxSpan d a + 1 < boxPopulation d)

def orderedInputs : Run ((Fin m → ℕ) × (Fin m → ℕ)) :=
  let perm := (ClassicalOrdering.ordering d a).value
  let ds := collect (fun j : Fin m => (⟨d (perm.forward[j.val]), [.read, .read, .write]⟩ : Run ℕ))
  let as := collect (fun j : Fin m => (⟨a (perm.forward[j.val]), [.read, .read, .write]⟩ : Run ℕ))
  ⟨(ds.value, as.value), ds.trace ++ as.trace⟩

theorem orderedInputs_value : (orderedInputs d a).value = (orderedD d a, orderedA d a) := by
  simp only [orderedInputs, collect, ClassicalOrdering.stored_forward]

theorem orderedInputs_cost : (orderedInputs d a).cost = 6 * m := by
  have hd' := collect_cost (fun j : Fin m =>
    (⟨d ((ClassicalOrdering.ordering d a).value.forward[j.val]), [.read, .read, .write]⟩ : Run ℕ))
  have ha' := collect_cost (fun j : Fin m =>
    (⟨a ((ClassicalOrdering.ordering d a).value.forward[j.val]), [.read, .read, .write]⟩ : Run ℕ))
  simp only [Run.cost, List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hd' ha'
  simp only [orderedInputs, Run.cost, List.length_append]
  omega

def thresholdRun : Run ℕ :=
  let dev := ClassicalStructuralArithmetic.deviation (orderedD d a) (orderedA d a)
  let pop := ClassicalStructuralArithmetic.population d
  let cut := ClassicalStructuralArithmetic.ceilDivide (dev.value.toNat * dev.value.toNat) (34 * 34 * pop.value)
  ⟨cut.value, dev.trace ++ pop.trace ++ [.read, .multiply, .multiply, .multiply, .write] ++ cut.trace⟩

theorem thresholdRun_value : (thresholdRun d a).value = threshold (visible d a) (boxPopulation d) := by
  simp only [thresholdRun, ClassicalStructuralArithmetic.ceilDivide_value,
    ClassicalStructuralArithmetic.deviation_value, ClassicalStructuralArithmetic.population_value,
    threshold, visible, pow_two]

theorem thresholdRun_cost : (thresholdRun d a).cost ≤ 32 * (m + 1) ^ 2 := by
  have hd' := ClassicalStructuralArithmetic.deviation_cost (orderedD d a) (orderedA d a)
  have hp := ClassicalStructuralArithmetic.population_cost d
  have hc := ClassicalStructuralArithmetic.ceilDivide_cost
    ((ClassicalStructuralArithmetic.deviation (orderedD d a) (orderedA d a)).value.toNat *
      (ClassicalStructuralArithmetic.deviation (orderedD d a) (orderedA d a)).value.toNat)
    (34 * 34 * (ClassicalStructuralArithmetic.population d).value)
  simp only [thresholdRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  nlinarith

def planRun := ClassicalCoreConstruction.construct (orderedD d a) (orderedA d a)
  (fun j => hd (StabilityOrdering.ordering d a j)) (ordered_certificate d a hd ha hpess).1

theorem planRun_value : (planRun d a hd ha hpess).value = (familyPlan d a hd ha hpess).val :=
  ClassicalCoreConstruction.construct_value ..

def startupUse : Usage where
  classicalOps := (ClassicalOrdering.ordering d a).cost + (orderedInputs d a).cost +
    (planRun d a hd ha hpess).cost + (ClassicalCoreCandidates.tags (familyPlan d a hd ha hpess).val).cost +
    (thresholdRun d a).cost
  retainedRecords := 1000 * (m + 1) ^ 2

theorem startup_work : (startupUse d a hd ha hpess).work ≤ 256 * (m + 1) ^ 2 := by
  have ho := ClassicalOrdering.ordering_cost d a
  have hi := orderedInputs_cost d a
  have hp := ClassicalCoreConstruction.construct_cost (orderedD d a) (orderedA d a)
    (fun j => hd (StabilityOrdering.ordering d a j)) (ordered_certificate d a hd ha hpess).1
  have ht := ClassicalCoreCandidates.tags_cost (familyPlan d a hd ha hpess).val
  have hd' := thresholdRun_cost d a
  change _ + _ + _ + _ + _ + 0 + 0 ≤ _
  change (planRun d a hd ha hpess).cost ≤ _ at hp
  nlinarith

def liftPair (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) :=
  ClassicalCoreData.pairOption (ClassicalFamilyRecovery.orderedLift d a hd ha hpess
    (ClassicalOrdering.ordering d a).value (ClassicalOrdering.ordering_correct d a) tag ht)

theorem liftPair_value (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) (o) :
    (liftPair d a hd ha hpess tag ht o).value =
      o.map (fun xy => (familyLift d a hd ha hpess tag ht xy.1, familyLift d a hd ha hpess tag ht xy.2)) := by
  simp only [liftPair, ClassicalCoreData.pairOption_value, ClassicalFamilyRecovery.orderedLift_value]

theorem liftPair_cost (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) (o) :
    (liftPair d a hd ha hpess tag ht o).cost ≤ 34 * m + 8 := by
  have h := ClassicalCoreData.pairOption_cost _ (17 * m + 2)
    (ClassicalFamilyRecovery.orderedLift_cost d a hd ha hpess
      (ClassicalOrdering.ordering d a).value (ClassicalOrdering.ordering_correct d a) tag ht) o
  simpa only [liftPair, show 2 * (17 * m + 2) + 4 = 34 * m + 8 by ring] using h

noncomputable def candidateRun (S : ℕ) (hS : 1 ≤ S)
    (tag : Tag (familyPlan d a hd ha hpess).val) :
    Execution (Option (Input (familyPlan d a hd ha hpess).val tag × Input (familyPlan d a hd ha hpess).val tag)) :=
  NativeCoreCandidate.run (orderedD d a) (orderedA d a)
    (fun j => le_trans (by decide) (hd (StabilityOrdering.ordering d a j)))
    (familyPlan d a hd ha hpess).val tag S (thresholdRun d a).value hS

theorem candidateRun_flow (S : ℕ) (hS : 1 ≤ S)
    (tag : Tag (familyPlan d a hd ha hpess).val) :
    (candidateRun d a hd ha hpess S hS tag).flow =
      CoreResourceExecution.candidateRun (NativeCoreWidths.description d a hd ha hpess tag)
        S (threshold (visible d a) (boxPopulation d)) hS := by
  simp only [candidateRun, NativeCoreCandidate.run_flow, thresholdRun_value, NativeCoreWidths.description]

noncomputable def liftedRun (S : ℕ) (hS : 1 ≤ S)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) : Execution (Option (DigitBox d × DigitBox d)) :=
  (candidateRun d a hd ha hpess S hS tag).processed (liftPair d a hd ha hpess tag ht) (100 * (m + 1) ^ 2)

theorem liftedRun_output (S : ℕ) (hS : 1 ≤ S)
    (tag : Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ tags (familyPlan d a hd ha hpess).val) :
    (liftedRun d a hd ha hpess S hS tag ht).output =
      IntegerCoreSchedule.liftedCandidate d a hd ha hpess S hS tag ht := by
  rw [liftedRun, Execution.processed_output]
  simp only [liftPair_value]
  change mapLaw (candidateRun d a hd ha hpess S hS tag).flow.output _ = _
  rw [candidateRun_flow, CoreResourceExecution.candidateRun_output]
  rfl

noncomputable def attempts (S : ℕ) (hS : 1 ≤ S) : List (Execution (Option (DigitBox d × DigitBox d))) :=
  (IntegerCoreSchedule.tagList (familyPlan d a hd ha hpess).val).attach.map
    (fun tag => liftedRun d a hd ha hpess S hS tag.val ((IntegerCoreSchedule.tagList_mem _ _).mp tag.property))

theorem attempts_length (S : ℕ) (hS : 1 ≤ S) : (attempts d a hd ha hpess S hS).length ≤ m + 1 := by
  simpa only [attempts, List.length_map, List.length_attach] using
    IntegerCoreSchedule.tagList_length (familyPlan d a hd ha hpess).val

noncomputable def run (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  ((scheduleRun (attempts d a hd ha hpess S hS)).retain (startupUse d a hd ha hpess).retainedRecords).prepend
    [] (startupUse d a hd ha hpess)

theorem run_output (S : ℕ) (hS : 1 ≤ S) :
    (run d a hd ha hpess S hS).output = IntegerCoreSchedule.solverLaw d a hd ha hpess S hS := by
  rw [run, Execution.prepend_output, Execution.retain_output, scheduleRun_output]
  simp only [attempts, List.map_map, Function.comp_def, liftedRun_output, IntegerCoreSchedule.solverLaw]

theorem run_success (S : ℕ) (hS : 1 ≤ S) (hbranch : H * boxPopulation d < visible d a * S) :
    (2 : ℝ) / 3 ≤ success (run d a hd ha hpess S hS).output := by
  rw [run_output]
  exact IntegerCoreSchedule.solverLaw_success d a hd ha hpess S hS hbranch

theorem run_support (S : ℕ) (hS : 1 ≤ S) (xy : DigitBox d × DigitBox d)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ IntegerCoreSchedule.originalKey d a xy.1 = IntegerCoreSchedule.originalKey d a xy.2)) :
    (run d a hd ha hpess S hS).output.weight (some xy) = 0 := by
  rw [run_output]
  exact IntegerCoreSchedule.solverLaw_support d a hd ha hpess S hS xy hbad

end PESS.NativeCoreExecution
