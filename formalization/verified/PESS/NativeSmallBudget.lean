module

public import PESS.NativeSmallExecution
public import PESS.KernelCompactExecutionBounds
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Complete repeated native small-branch work in the original input scale. -/

namespace PESS.NativeSmallBudget

open scoped BigOperators
open CarryCore CompactBoxSplit StabilityProfile StabilityFourier MainResourceBounds
open NumericSamplerResources NativeCompactCost NativeSmallExecution
open QuantumUniformSolver QuantumExcessExecution StabilityDispatch StabilityBranchBudget

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h))

theorem attemptWork_bound (B K : ℕ)
    (hsource : NativeSamplerCost.preparationEvents d a (QuantumNumericSampler.precision B) B ≤ K)
    (hfixed : NativeSamplerCost.zeroEvents q+1+
      NativeSamplerCost.measurementEvents (q := q) (QuantumNumericSampler.precision B) ≤ K)
    (hquery : CompactExecutionBounds.workScale (q := q) d i h table ≤ K) :
    attemptWork d a i h table B ≤
      4 * (naturalIterationCap B + 2*SearchExecution.searchCap (Right d i h)) * K := by
  have hc : 1 ≤ naturalIterationCap B := Nat.one_le_pow _ _ (by decide)
  have hprep := Nat.mul_le_mul_left (2*naturalIterationCap B) hsource
  have hfix := Nat.mul_le_mul_left (naturalIterationCap B) hfixed
  have hmeas := Nat.mul_le_mul_right
    (NativeSamplerCost.measurementEvents (q := q) (QuantumNumericSampler.precision B)) hc
  have hqry := Nat.mul_le_mul_left (2*SearchExecution.searchCap (Right d i h)) hquery
  unfold attemptWork NativeSamplerCost.attemptCap
  nlinarith

theorem scheduleWork_bound (bs : List ℕ) (K : ℕ)
    (hsource : ∀B ∈ bs, NativeSamplerCost.preparationEvents d a (QuantumNumericSampler.precision B) B ≤ K)
    (hfixed : ∀B ∈ bs, NativeSamplerCost.zeroEvents q+1+
      NativeSamplerCost.measurementEvents (q := q) (QuantumNumericSampler.precision B) ≤ K)
    (hquery : CompactExecutionBounds.workScale (q := q) d i h table ≤ K) :
    scheduleWork d a i h table bs ≤
      4 * (bs.map (fun B => 1024 * (naturalIterationCap B+
        2*SearchExecution.searchCap (Right d i h)))).sum * K := by
  induction bs with
  | nil => simp [scheduleWork]
  | cons B bs ih =>
      have hb := attemptWork_bound d a i h table B K (hsource B (by simp)) (hfixed B (by simp)) hquery
      have ht := ih (fun C hC => hsource C (by simp [hC])) (fun C hC => hfixed C (by simp [hC]))
      simp only [scheduleWork, List.map_cons, List.sum_cons] at *
      nlinarith

attribute [local irreducible] IntegerAlgorithm.kernelDescription IntegerAlgorithm.kernelModulus
  NativeLoaderExecution.builder RawLoaderProgram.alpha RawLoaderProgram.beta RawCoefficientProgram.padded

omit [NeZero q] in
theorem kernel_scheduleWork (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a+1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S)
    (hSM : S < boxPopulation (IntegerAlgorithm.kernelDescription d a hd ha hpess).radix)
    (hquarter : S^4 ≤ boxPopulation d) (hbranch : visible d a*S ≤ H*boxPopulation d)
    (weights : Fin (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension →
      ZMod (IntegerAlgorithm.kernelModulus d a hd ha hpess)) :
    let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    let c := choose D.radix D.positive S hS hSM
    letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
    (scheduleWork D.radix weights c.index c.lowSize (chosenTable D.radix weights D.positive S hS hSM)
      (guessSchedule (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S)) : ℝ) ≤
      (4*419692544*10^24*12^15 : ℝ) * (inputBits d a+30 : ℕ)^16 *
        (Real.sqrt (boxPopulation d)/S) := by
  dsimp only
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let c := choose D.radix D.positive S hS hSM
  letI : Nonempty (Right D.radix c.index c.lowSize) := ⟨zeroRight D.radix D.positive c.index c.lowSize⟩
  let table := chosenTable D.radix weights D.positive S hS hSM
  let Delta := ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S
  let K := NativeSamplerCost.inputPolynomial (inputBits d a)
  have hs := scheduleWork_bound D.radix weights c.index c.lowSize table (guessSchedule Delta) K
    (fun B hB => (NativeSamplerCost.kernel_localCosts d a hd ha hpess S B hS hB weights).1)
    (fun B hB => (NativeSamplerCost.kernel_localCosts d a hd ha hpess S B hS hB weights).2)
    (KernelCompactExecutionBounds.kernel_workScale d a hd ha hpess S hS hSM weights)
  have he : kernelSmallIterations d a hd ha hpess S hS =
      QuantumNumericSchedule.iterationBudget (R := Right D.radix c.index c.lowSize) Delta := by
    unfold kernelSmallIterations
    dsimp only
    rw [dite_eq_left hSM]
    change QuantumNumericSchedule.iterationBudget (R := Right D.radix c.index c.lowSize)
      (ModularBoxSchedule.threshold (boxPopulation D.radix) S) = _
    exact congrArg (fun M => QuantumNumericSchedule.iterationBudget (R := Right D.radix c.index c.lowSize)
      (ModularBoxSchedule.threshold M S)) (kernelDescription_population d a hd ha hpess)
  have hb := kernelSmallIterations_input_bound d a hd ha hpess S hS hquarter hbranch
  rw [he] at hb
  have hsr : (scheduleWork D.radix weights c.index c.lowSize table (guessSchedule Delta) : ℝ) ≤
      4*(QuantumNumericSchedule.iterationBudget (R := Right D.radix c.index c.lowSize) Delta : ℝ)*K := by
    exact_mod_cast hs
  apply hsr.trans
  calc
    _ ≤ 4*(419692544*(inputBits d a+30 : ℕ)*(Real.sqrt (boxPopulation d)/S))*K := by
      gcongr
      exact hb.trans (by gcongr <;> norm_num)
    _ = _ := by
      simp only [K, NativeSamplerCost.inputPolynomial, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

end PESS.NativeSmallBudget
