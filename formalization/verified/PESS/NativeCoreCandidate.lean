module

public import PESS.ClassicalCoreData
public import PESS.NativeCoreWidths
public import PESS.HybridClassicalExecution

@[expose] public section

/-! Executed core candidates.  Enumeration evaluates every comparison key;
the dense branch uses the concrete hybrid quantum routine and decodes its
measured answers by the counted coordinate transports. -/

namespace PESS.NativeCoreCandidate

open scoped BigOperators
open CarryCore CoreProductEncoding CoreFamilyUniform ClassicalCoordinates
open ClassicalCoreData HybridExecution DenseAlgorithmBinTrace DenseBin DenseAlgorithmLaw

set_option maxHeartbeats 3000000

variable {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 1 ≤ d j) (p : Plan d) (tag : Tag p)

def population : Run ℕ :=
  ClassicalCoordinates.product (List.ofFn (fields d a hd p tag).value.1)

theorem population_value : (population d a hd p tag).value = Fintype.card (Input p tag) := by
  rw [population, ClassicalCoordinates.product_value, fields_value, List.prod_ofFn]
  rw [← CoreAlgorithmLaw.inputs_length (familyDescription d a hd p tag), CoreAlgorithmLaw.inputs, List.length_ofFn]

theorem population_cost : (population d a hd p tag).cost ≤ 3 * (m + 1) := by
  rw [population, ClassicalCoordinates.product_cost, List.length_ofFn]
  exact Nat.mul_le_mul_left 3 (ClassicalDescriptionTransport.family_dimension d a hd p tag)

def setupUse : Usage where
  classicalOps := (fields d a hd p tag).cost +
    (ClassicalOrdinaryProgram.construct (familyDescription d a hd p tag)).2 +
    (population d a hd p tag).cost + 4
  retainedRecords := 100 * (m + 1) ^ 2 +
    4 * DenseWholeCost.inputWidth (CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag))

def enumUse : Usage where
  classicalOps := (inputs d a hd p tag).cost + (preparation d a hd p tag).2
  retainedRecords := 8 * (m + 1) * Fintype.card (Input p tag) + 100 * (m + 1) ^ 2

noncomputable def enumerateRun : Execution (Option (Input p tag × Input p tag)) :=
  Execution.atom (pureLaw (preparation d a hd p tag).1.collision)
    [.classical ((DenseAlgorithmDictionaryCost.prepareWithCost (CoreFamilyUniform.key d a p tag)
      (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag))).2 +
      (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag)).length)]
    (enumUse d a hd p tag)

theorem enumerate_flow : (enumerateRun d a hd p tag).flow =
    CoreResourceExecution.enumerateRun (familyDescription d a hd p tag) := by
  simp only [enumerateRun, Execution.atom, preparation_value, CoreResourceExecution.enumerateRun]

theorem enumerate_overhead : (enumerateRun d a hd p tag).Overhead (128 * (m + 1) ^ 2 : ℕ) := by
  have hi := inputs_cost d a hd p tag
  have hp := preparation_cost d a hd p tag
  have hfactor : 64 * (m + 1) + 1 ≤ 128 * (m + 1) ^ 2 := by nlinarith
  have hp' := Nat.mul_le_mul_right
    (DenseAlgorithmDictionaryCost.prepareWithCost (CoreFamilyUniform.key d a p tag)
      (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag))).2 hfactor
  have hi' := Nat.mul_le_mul_right (Fintype.card (Input p tag))
    (show 50 * (m + 1) ^ 2 ≤ 128 * (m + 1) ^ 2 by omega)
  apply Execution.atom_overhead
  have hsum : (enumUse d a hd p tag).work ≤ 128 * (m + 1) ^ 2 *
      ((DenseAlgorithmDictionaryCost.prepareWithCost (CoreFamilyUniform.key d a p tag)
        (CoreAlgorithmLaw.inputs (familyDescription d a hd p tag))).2 + Fintype.card (Input p tag)) := by
    change (inputs d a hd p tag).cost + (preparation d a hd p tag).2 + 0 + 0 ≤ _
    nlinarith only [hi, hp, hp', hi']
  simpa only [traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Event.count, add_zero, CoreAlgorithmLaw.inputs_length] using
    (show ((enumUse d a hd p tag).work : ℝ) ≤ _ by exact_mod_cast hsum)

def decodePair := pairOption (ClassicalDescriptionTransport.familyOrdinaryDecode d a hd p tag)

theorem decodePair_value (o) : (decodePair d a hd p tag o).value =
    Option.map (fun xy =>
      ((CountingOrdinaryBridge.descriptionEquiv (familyDescription d a hd p tag)).symm xy.1,
       (CountingOrdinaryBridge.descriptionEquiv (familyDescription d a hd p tag)).symm xy.2)) o := by
  simp only [decodePair, pairOption_value, ClassicalDescriptionTransport.familyOrdinaryDecode_value]

theorem decodePair_cost (o) : (decodePair d a hd p tag o).cost ≤ 12 * m + 18 := by
  have h := pairOption_cost (ClassicalDescriptionTransport.familyOrdinaryDecode d a hd p tag)
    (6 * m + 7) (ClassicalDescriptionTransport.familyOrdinaryDecode_cost d a hd p tag) o
  simpa only [decodePair, show 2 * (6 * m + 7) + 4 = 12 * m + 18 by ring] using h

noncomputable def denseRun (S Δ : ℕ) (hS : 1 ≤ S) (hSN : S < Fintype.card (Input p tag)) :
    Execution (Option (Input p tag × Input p tag)) :=
  (DenseHybridRun.run (CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag))
    S Δ hS (by simpa only [CountingOrdinaryBridge.description_card] using hSN)).processed
    (decodePair d a hd p tag) (100 * (m + 1) ^ 2)

theorem dense_flow (S Δ : ℕ) (hS : 1 ≤ S) (hSN : S < Fintype.card (Input p tag)) :
    (denseRun d a hd p tag S Δ hS hSN).flow =
      CoreResourceExecution.denseRun (familyDescription d a hd p tag) S Δ hS hSN := by
  simp only [denseRun, Execution.processed, DenseHybridRun.run_flow, decodePair_value,
    CoreResourceExecution.denseRun]

noncomputable def body (S Δ : ℕ) (hS : 1 ≤ S) : Execution (Option (Input p tag × Input p tag)) :=
  if hsmall : (population d a hd p tag).value ≤ S then enumerateRun d a hd p tag
  else if (population d a hd p tag).value ≤ Δ then Execution.atom QuantumUniformSolver.failLaw [] Usage.empty
  else denseRun d a hd p tag S Δ hS (by rw [population_value] at hsmall; omega)

theorem body_flow (S Δ : ℕ) (hS : 1 ≤ S) :
    (body d a hd p tag S Δ hS).flow =
      CoreResourceExecution.candidateRun (familyDescription d a hd p tag) S Δ hS := by
  unfold body CoreResourceExecution.candidateRun
  simp only [population_value]
  split_ifs <;> first | exact enumerate_flow d a hd p tag | rfl | exact dense_flow d a hd p tag S Δ hS _

noncomputable def run (S Δ : ℕ) (hS : 1 ≤ S) : Execution (Option (Input p tag × Input p tag)) :=
  ((body d a hd p tag S Δ hS).retain (setupUse d a hd p tag).retainedRecords).prepend [] (setupUse d a hd p tag)

theorem run_flow (S Δ : ℕ) (hS : 1 ≤ S) :
    (run d a hd p tag S Δ hS).flow =
      CoreResourceExecution.candidateRun (familyDescription d a hd p tag) S Δ hS := by
  change ((body d a hd p tag S Δ hS).flow.prepend []) = _
  rw [body_flow]
  rfl

theorem run_output (S Δ : ℕ) (hS : 1 ≤ S) :
    (run d a hd p tag S Δ hS).output = CoreAlgorithmLaw.candidate (familyDescription d a hd p tag) S Δ hS := by
  change (run d a hd p tag S Δ hS).flow.output = _
  rw [run_flow, CoreResourceExecution.candidateRun_output]

theorem body_workBound (S Δ : ℕ) (hS : 1 ≤ S) (F b : ℝ) (hF : 0 ≤ F) (hb : 0 ≤ b)
    (henum : (128 * (m + 1) ^ 2 : ℕ) ≤ F)
    (hdense : (DenseHybridResources.factor (CountingOrdinaryBridge.descriptionProgram
      (familyDescription d a hd p tag)) : ℝ) ≤ F)
    (hmacro : (CoreResourceExecution.candidateRun (familyDescription d a hd p tag) S Δ hS).Bounded b) :
    (body d a hd p tag S Δ hS).WorkBound (F * b + (12 * m + 18 : ℕ)) := by
  unfold body
  simp only [population_value]
  unfold CoreResourceExecution.candidateRun at hmacro
  split_ifs with hs hk
  · simp only [dif_pos hs] at hmacro
    have he := Execution.overhead_mono _ _ F henum (enumerate_overhead d a hd p tag)
    have hflow : (enumerateRun d a hd p tag).flow.Bounded b := by rw [enumerate_flow]; exact hmacro
    exact Execution.workBound_mono _ (Execution.overhead_workBound _ F b hF he hflow)
      (le_add_of_nonneg_right (by positivity))
  · intro h
    simp only [Execution.atom, Usage.work_empty, Nat.cast_zero]
    positivity
  · let program := CountingOrdinaryBridge.descriptionProgram (familyDescription d a hd p tag)
    simp only [dif_neg hs, if_neg hk] at hmacro
    let e := DenseHybridRun.run program S Δ hS
      (by simpa only [program, CountingOrdinaryBridge.description_card] using (show S < Fintype.card (Input p tag) by omega))
    have he : e.Overhead F :=
      Execution.overhead_mono _ _ F hdense (DenseHybridResources.run_overhead program S Δ hS _)
    have hflow : e.flow.Bounded b := by
      dsimp only [e]
      rw [DenseHybridRun.run_flow]
      exact hmacro
    have hw := Execution.overhead_workBound e F b hF he hflow
    exact Execution.processed_workBound e (decodePair d a hd p tag) (100 * (m + 1) ^ 2)
      (12 * m + 18) (F * b) hw (decodePair_cost d a hd p tag)

end PESS.NativeCoreCandidate
