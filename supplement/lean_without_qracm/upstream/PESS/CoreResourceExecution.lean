module

public import PESS.CoreResourceWidths
public import PESS.DenseWholeCost

@[expose] public section

/-!
# Counted execution of the complete adjacent-core schedule

The returned law is exactly the integer algorithm's actual large-structure
branch. Its trace charges the concrete dense procedures, enumeration and
sorting, and all attempted cores. The polynomial factor below is proved in
the *original* input length. These are word/decoder macros: the structural
constructor and witness-lift bit circuits remain a separate refinement.
-/

namespace PESS.CoreResourceExecution

open scoped BigOperators
open PESS.CarryCore PESS.CoreProductEncoding PESS.DenseBin PESS.DenseAlgorithmLaw
open PESS.DenseAlgorithmExecution PESS.DenseAlgorithmBinTrace PESS.AlgorithmComposition
open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityReductions
open PESS.StabilityDispatch PESS.StabilityBranchBudget PESS.MainResourceBounds

section Generic

variable {X : Type} [Fintype X] [DecidableEq X] {f : X → ℤ}

noncomputable def enumerateRun (D : Description X f) : Execution (Option (X × X)) :=
  let xs := PESS.CoreAlgorithmLaw.inputs D
  let table := PESS.DenseAlgorithmDictionaryCost.prepareWithCost f xs
  Execution.atom (pureLaw table.1.collision)
    [.classical (table.2 + xs.length)]

theorem enumerateRun_output (D : Description X f) :
    (enumerateRun D).output = PESS.CoreAlgorithmLaw.enumerate D := by
  rw [enumerateRun, Execution.atom_output, PESS.DenseAlgorithmDictionaryCost.prepare_output]
  rfl

theorem enumerateRun_bounded (D : Description X f) :
    (enumerateRun D).Bounded (8 * (Nat.log2 (Fintype.card X) + 1) * Fintype.card X : ℕ) := by
  intro history
  have h := PESS.DenseAlgorithmDictionaryCost.prepare_work f (PESS.CoreAlgorithmLaw.inputs D)
  rw [PESS.CoreAlgorithmLaw.inputs_length] at h
  have hh : (PESS.DenseAlgorithmDictionaryCost.prepareWithCost f (PESS.CoreAlgorithmLaw.inputs D)).2 +
      (PESS.CoreAlgorithmLaw.inputs D).length ≤ 8 * (Nat.log2 (Fintype.card X) + 1) * Fintype.card X := by
    rw [PESS.CoreAlgorithmLaw.inputs_length]
    nlinarith
  simpa only [enumerateRun, Execution.atom, traceCount, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Event.count, add_zero] using (show (_ : ℝ) ≤ _ by exact_mod_cast hh)

noncomputable def denseRun (D : Description X f) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Execution (Option (X × X)) :=
  (PESS.DenseAlgorithmEndToEnd.run (PESS.CountingOrdinaryBridge.descriptionProgram D) S Δ hS
    (by simpa only [PESS.CountingOrdinaryBridge.description_card] using hSN)).mapped
    (Option.map (fun xy => ((PESS.CountingOrdinaryBridge.descriptionEquiv D).symm xy.1,
      (PESS.CountingOrdinaryBridge.descriptionEquiv D).symm xy.2)))

theorem denseRun_output (D : Description X f) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) :
    (denseRun D S Δ hS hSN).output = PESS.CoreAlgorithmLaw.dense D S Δ hS hSN := by
  rw [denseRun, Execution.mapped_output, PESS.DenseAlgorithmEndToEnd.run_output]
  rfl

noncomputable def candidateRun (D : Description X f) (S Δ : ℕ) (hS : 1 ≤ S) :
    Execution (Option (X × X)) :=
  if hsmall : Fintype.card X ≤ S then enumerateRun D
  else if Fintype.card X ≤ Δ then Execution.atom PESS.QuantumUniformSolver.failLaw []
  else denseRun D S Δ hS (by omega)

theorem candidateRun_output (D : Description X f) (S Δ : ℕ) (hS : 1 ≤ S) :
    (candidateRun D S Δ hS).output = PESS.CoreAlgorithmLaw.candidate D S Δ hS := by
  unfold candidateRun PESS.CoreAlgorithmLaw.candidate
  split_ifs <;> first | exact enumerateRun_output D | exact Execution.atom_output _ _ | exact denseRun_output D S Δ hS _

end Generic

section Schedule

variable {A : Type} [Fintype A] [DecidableEq A]

noncomputable def runSchedule : List (Execution (Option A)) → Execution (Option A)
  | [] => Execution.atom PESS.QuantumUniformSolver.failLaw []
  | e :: es => e.followed (runSchedule es)

theorem runSchedule_output (es : List (Execution (Option A))) :
    (runSchedule es).output = schedule (es.map Execution.output) := by
  induction es with
  | nil => exact Execution.atom_output _ _
  | cons e es ih => simp only [runSchedule, Execution.followed_output, List.map_cons, schedule, ih]

theorem runSchedule_bounded (es : List (Execution (Option A))) (b : ℝ) (hb : 0 ≤ b)
    (hall : ∀e ∈ es, e.Bounded b) : (runSchedule es).Bounded (es.length * b) := by
  induction es with
  | nil =>
      intro history
      simp [runSchedule, Execution.atom, traceCount]
  | cons e es ih =>
      have htail := ih (fun x hx => hall x (by simp [hx]))
      have he := hall e (by simp)
      have hc := Execution.followed_bounded e (runSchedule es) b (es.length * b) (by positivity) he htail
      simpa only [runSchedule, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hc

end Schedule

variable {m : ℕ}

/-- One explicit polynomial in the original complete input length. -/
def coefficient (I : ℕ) : ℝ := (4398046511104 * 2177 + 8) * (I + 10 : ℕ) ^ 12

theorem log2_le_of_le_power (M B : ℕ) (h : M ≤ 2 ^ B) : Nat.log2 M ≤ B := by
  by_cases hz : M = 0
  · simp [hz]
  · have hp : M < 2 ^ (B + 1) := by rw [pow_succ]; have := Nat.two_pow_pos B; omega
    have hh := (Nat.log2_lt hz).mpr hp
    omega

set_option maxHeartbeats 2000000 in
/-- Every generated core, including unsuccessful cores and skipped cores,
has a same-history cap expressed in the original input length. -/
theorem candidateRun_bounded (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : H * boxPopulation d < visible d a * S)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val) :
    let D := familyDescription (orderedD d a) (orderedA d a)
      (fun i => le_trans (by decide) (hd (PESS.StabilityOrdering.ordering d a i)))
      (familyPlan d a hd ha hpess).val tag
    (candidateRun D S (threshold (visible d a) (boxPopulation d)) hS).Bounded
      (coefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)) := by
  dsimp only
  let D := familyDescription (orderedD d a) (orderedA d a)
    (fun i => le_trans (by decide) (hd (PESS.StabilityOrdering.ordering d a i)))
    (familyPlan d a hd ha hpess).val tag
  let M := Fintype.card (PESS.CoreFamilyUniform.Input (familyPlan d a hd ha hpess).val tag)
  let Δ := threshold (visible d a) (boxPopulation d)
  let I := inputBits d a
  have hN : 0 < boxPopulation d := by omega
  have hA := visible_pos d a hd ha hpess
  have hΔ : 0 < Δ := threshold_pos _ _ hA hN
  have hMr : (M : ℤ) < 64 * (visible d a : ℤ) := by
    have hh := (integer_family_correct d a hd ha hpess).2.1 tag
    rw [← visible_cast d a hd ha hpess] at hh
    exact hh
  have hM : M < 64 * visible d a := by exact_mod_cast hMr
  have hden : M ≤ S * Δ := (dense_budget _ _ _ _ hA hN hbranch hM).le
  have hthreshold : (visible d a : ℝ) ^ 2 ≤ 34 ^ 2 * (boxPopulation d : ℝ) * Δ := by
    exact_mod_cast threshold_lower (visible d a) (boxPopulation d) hN
  have hscale := dense_runtime_bound (visible d a : ℝ) (boxPopulation d : ℝ) (S : ℝ) (M : ℝ) (Δ : ℝ)
    (by exact_mod_cast hA) (by exact_mod_cast hN) (by exact_mod_cast hS) (by positivity)
    (by exact_mod_cast hΔ) (by exact_mod_cast hquarter) (by exact_mod_cast hM.le) hthreshold
  have ht := table_absorbed (boxPopulation d : ℝ) (S : ℝ) (by positivity)
    (by exact_mod_cast hS) (by exact_mod_cast hquarter)
  have hcoeff0 : 0 ≤ coefficient I := by unfold coefficient; positivity
  change (candidateRun D S Δ hS).Bounded _
  unfold candidateRun
  split_ifs with hsmall hskip
  · have hb := enumerateRun_bounded D
    have hMN : M ≤ boxPopulation d := by
      have hs : S ≤ S ^ 4 := Nat.le_pow (by omega)
      exact hsmall.trans (hs.trans hquarter)
    have hlog := log2_le_of_le_power M (digitBits d) (hMN.trans (population_le_pow_digitBits d))
    have hi := digitBits_le_inputBits d a
    have hlogI : Nat.log2 M + 1 ≤ I + 1 := by omega
    have hpow : I + 1 ≤ (I + 10) ^ 12 :=
      (by omega : I + 1 ≤ I + 10).trans (Nat.le_pow (by omega))
    have hlogr : ((Nat.log2 M + 1 : ℕ) : ℝ) ≤ ((I + 10 : ℕ) : ℝ) ^ 12 := by
      exact_mod_cast hlogI.trans hpow
    have hMt : (M : ℝ) ≤ Real.sqrt (boxPopulation d) / S :=
      (by exact_mod_cast hsmall : (M : ℝ) ≤ S).trans ht
    have hprod := mul_le_mul hlogr hMt (by positivity : (0 : ℝ) ≤ M)
      (by positivity : (0 : ℝ) ≤ ((I + 10 : ℕ) : ℝ) ^ 12)
    intro history
    have hbound := hb history
    have htarget : (8 * (Nat.log2 M + 1) * M : ℕ) ≤
        coefficient I * (Real.sqrt (boxPopulation d) / S) := by
      unfold coefficient
      push_cast
      have hscale' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 8)
      have hn : 0 ≤ (I + 10 : ℝ) ^ 12 * (Real.sqrt (boxPopulation d) / S) := by positivity
      push_cast at hscale'
      nlinarith only [hscale', hn]
    exact hbound.trans htarget
  · intro history
    simp only [Execution.atom, traceCount, List.map_nil, List.sum_nil, Nat.cast_zero]
    positivity
  · have hrun := PESS.DenseWholeCost.run_bounded (PESS.CountingOrdinaryBridge.descriptionProgram D)
      S Δ hS (by simpa only [PESS.CountingOrdinaryBridge.description_card] using (show S < M by omega))
      hΔ (by simpa only [PESS.CountingOrdinaryBridge.description_card] using hden)
    have hw := PESS.CoreResourceWidths.ordered_family_inputWidth d a hd ha hpess tag
    have hwr : (PESS.DenseWholeCost.inputWidth (PESS.CountingOrdinaryBridge.descriptionProgram D) : ℝ) ≤
        ((I + 10 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hw
    have hp : (PESS.DenseWholeCost.inputWidth (PESS.CountingOrdinaryBridge.descriptionProgram D) : ℝ) ^ 6 ≤
        ((I + 10 : ℕ) : ℝ) ^ 12 := by
      have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ PESS.DenseWholeCost.inputWidth
        (PESS.CountingOrdinaryBridge.descriptionProgram D)) hwr 6
      simpa only [← pow_mul] using hh
    have hs : PESS.DenseWholeCost.scale (PESS.CountingOrdinaryBridge.descriptionProgram D) S Δ ≤
        2177 * (Real.sqrt (boxPopulation d) / S) := by
      simpa only [PESS.DenseWholeCost.scale, PESS.CountingOrdinaryBridge.description_card] using hscale
    have hprod := mul_le_mul hp hs
      (PESS.DenseWholeCost.scale_nonneg _ _ _)
      (by positivity : (0 : ℝ) ≤ ((I + 10 : ℕ) : ℝ) ^ 12)
    intro history
    have hh := hrun history
    change _ ≤ coefficient I * (Real.sqrt (boxPopulation d) / S)
    apply hh.trans
    unfold coefficient
    have hscaled := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4398046511104)
    have hn : 0 ≤ ((I + 10 : ℕ) : ℝ) ^ 12 * (Real.sqrt (boxPopulation d) / S) := by positivity
    nlinarith only [hscaled, hn]

noncomputable def liftedRun (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ PESS.CoreFamilyUniform.tags (familyPlan d a hd ha hpess).val) :
    Execution (Option (DigitBox d × DigitBox d)) :=
  (candidateRun (familyDescription (orderedD d a) (orderedA d a)
    (fun i => le_trans (by decide) (hd (PESS.StabilityOrdering.ordering d a i)))
    (familyPlan d a hd ha hpess).val tag) S (threshold (visible d a) (boxPopulation d)) hS).mapped
    (Option.map (fun xy => (familyLift d a hd ha hpess tag ht xy.1, familyLift d a hd ha hpess tag ht xy.2)))

theorem liftedRun_output (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (tag : PESS.CoreFamilyUniform.Tag (familyPlan d a hd ha hpess).val)
    (ht : tag ∈ PESS.CoreFamilyUniform.tags (familyPlan d a hd ha hpess).val) :
    (liftedRun d a hd ha hpess S hS tag ht).output =
      PESS.IntegerCoreSchedule.liftedCandidate d a hd ha hpess S hS tag ht := by
  rw [liftedRun, Execution.mapped_output, candidateRun_output]
  rfl

noncomputable def solverRun (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  runSchedule ((PESS.IntegerCoreSchedule.tagList (familyPlan d a hd ha hpess).val).attach.map
    (fun tag => liftedRun d a hd ha hpess S hS tag.val ((PESS.IntegerCoreSchedule.tagList_mem _ _).mp tag.property)))

theorem solverRun_output (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    (solverRun d a hd ha hpess S hS).output = PESS.IntegerCoreSchedule.solverLaw d a hd ha hpess S hS := by
  rw [solverRun, runSchedule_output]
  simp only [List.map_map, Function.comp_def, liftedRun_output, PESS.IntegerCoreSchedule.solverLaw]

/-- The entire actual adjacent-core schedule has the quarter tradeoff, with
an explicit polynomial in the original binary input length. -/
theorem solverRun_bounded (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : H * boxPopulation d < visible d a * S) :
    (solverRun d a hd ha hpess S hS).Bounded
      ((m + 1 : ℕ) * coefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)) := by
  let b := coefficient (inputBits d a) * (Real.sqrt (boxPopulation d) / S)
  have hb : 0 ≤ b := by unfold b coefficient; positivity
  have hall : ∀e ∈ ((PESS.IntegerCoreSchedule.tagList (familyPlan d a hd ha hpess).val).attach.map
      (fun tag => liftedRun d a hd ha hpess S hS tag.val
        ((PESS.IntegerCoreSchedule.tagList_mem _ _).mp tag.property))), e.Bounded b := by
    intro e he
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp he
    exact candidateRun_bounded d a hd ha hpess S hS hquarter hbranch tag.val
  have hs := runSchedule_bounded _ b hb hall
  have hl := PESS.IntegerCoreSchedule.tagList_length (familyPlan d a hd ha hpess).val
  intro history
  apply (hs history).trans
  simp only [List.length_map, List.length_attach]
  have hr : ((PESS.IntegerCoreSchedule.tagList (familyPlan d a hd ha hpess).val).length : ℝ) ≤
      (m + 1 : ℕ) := by exact_mod_cast hl
  have hh := mul_le_mul_of_nonneg_right hr hb
  simpa only [b, mul_assoc] using hh

/-- Functional correctness and the resource trace refer to one execution. -/
theorem solverRun_success (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hbranch : H * boxPopulation d < visible d a * S) :
    (2 : ℝ) / 3 ≤ success (solverRun d a hd ha hpess S hS).output := by
  rw [solverRun_output]
  exact PESS.IntegerCoreSchedule.solverLaw_success d a hd ha hpess S hS hbranch

end PESS.CoreResourceExecution
