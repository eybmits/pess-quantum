module

public import PESS.NativeIntegerExecution
public import PESS.NativeBinaryParameters

@[expose] public section

/-!
# Binary integer PESS with the rounded quarter-exponent budget

The returned execution is the complete native/coherent-memory integer
algorithm.  The integer table budget is `2^(n/4)`.  The strict pigeonhole
promise bounds every weight's bit length by `n`, so the displayed overhead
can also be expressed as a polynomial in `n` alone.  This is an upper-bound
theorem in the specified hybrid model, not a classical lower bound.
-/

namespace PESS.NativeBinaryExecution

open scoped BigOperators
open CarryCore StabilityFourier StabilityProfile MainResourceBounds
open BinaryResourceBounds HybridExecution DenseBin DenseAlgorithmLaw

set_option maxHeartbeats 4000000

variable (n : ℕ) (a : Fin n → ℕ)

variable (ha : ∀i, 0 < a i) (hpess : (∑i, a i) + 1 < 2 ^ n)

noncomputable def run : Execution (Option (DigitBox (fun _ : Fin n => 2) × DigitBox (fun _ : Fin n => 2))) :=
  NativeIntegerExecution.run (fun _ : Fin n => 2) a (fun _ => by decide) ha
    (promise n a hpess) (budget n) (budget_pos n)

theorem run_output : (run n a ha hpess).output =
    IntegerAlgorithm.solverLaw (fun _ : Fin n => 2) a (fun _ => by decide) ha
      (promise n a hpess) (budget n) (budget_pos n) := by
  exact NativeIntegerExecution.run_output ..

theorem run_correct :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧
      IntegerCoreSchedule.originalKey (fun _ : Fin n => 2) a xy.1 =
      IntegerCoreSchedule.originalKey (fun _ : Fin n => 2) a xy.2) →
      (run n a ha hpess).output.weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (run n a ha hpess).output := by
  rw [run_output]
  exact IntegerAlgorithm.solverLaw_correct ..

theorem run_workBound : (run n a ha hpess).WorkBound
    ((4 * 10 ^ 100 : ℝ) * (n + 11 : ℕ) ^ 80 * (budget n : ℝ)) := by
  have hquarter : budget n ^ 4 ≤ boxPopulation (fun _ : Fin n => 2) := by
    simpa only [binary_population] using budget_fourth n
  have h := NativeIntegerExecution.run_workBound (fun _ : Fin n => 2) a (fun _ => by decide) ha
    (promise n a hpess) (budget n) (budget_pos n) hquarter
  have hi : ((inputBits (fun _ : Fin n => 2) a + 100 : ℕ) : ℝ) ^ 40 ≤ ((n + 11 : ℕ) : ℝ) ^ 80 :=
    by exact_mod_cast input_polynomial n a hpess
  have hscale := quarter_scale n
  apply Execution.workBound_mono _ h
  rw [binary_population]
  calc
    _ ≤ (10 ^ 100 : ℝ) * ((n + 11 : ℕ) : ℝ) ^ 80 * (4 * (budget n : ℝ)) := by
      gcongr
    _ = _ := by ring

theorem run_space : (run n a ha hpess).SpaceBound
    (10 ^ 80 * (n + 11) ^ 80) (10 ^ 100 * budget n * (n + 11) ^ 80) := by
  have h := NativeIntegerExecution.run_space (fun _ : Fin n => 2) a (fun _ => by decide) ha
    (promise n a hpess) (budget n) (budget_pos n)
  have hi := input_polynomial n a hpess
  exact Execution.space_mono _ h (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ hi)

/-- Correctness, the native/read/classical quarter-exponent time bound,
and the live-space bound all refer to this one constructed execution. -/
theorem run_specification :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧
      IntegerCoreSchedule.originalKey (fun _ : Fin n => 2) a xy.1 =
      IntegerCoreSchedule.originalKey (fun _ : Fin n => 2) a xy.2) →
      (run n a ha hpess).output.weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (run n a ha hpess).output ∧
    (run n a ha hpess).WorkBound ((4 * 10 ^ 100 : ℝ) * (n + 11 : ℕ) ^ 80 * (budget n : ℝ)) ∧
    (run n a ha hpess).SpaceBound (10 ^ 80 * (n + 11) ^ 80)
      (10 ^ 100 * budget n * (n + 11) ^ 80) := by
  exact ⟨(run_correct n a ha hpess).1, (run_correct n a ha hpess).2,
    run_workBound n a ha hpess, run_space n a ha hpess⟩

end PESS.NativeBinaryExecution
