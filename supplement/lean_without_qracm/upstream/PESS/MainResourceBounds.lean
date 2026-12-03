module

public import PESS.IntegerAlgorithm
public import PESS.DenseAlgorithmRankExecution

@[expose] public section

/-!
# Original-input resource estimates for the integer reduction

The inequalities here concern named counters in the implemented schedules.
They do not identify a primitive quantum iteration with a unit-cost native
circuit. In particular, the small-kernel counter includes all actual numeric
sampler and witness-search iterations, but its arithmetic/circuit refinement
is a separate obligation.
-/

namespace PESS.MainResourceBounds

open scoped BigOperators
open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering PESS.StabilityReductions
open PESS.StabilityDispatch PESS.StabilityBranchBudget PESS.KernelStructure

variable {m : ℕ}

/-- The original binary lengths of all digit bounds. -/
def digitBits (d : Fin m → ℕ) : ℕ := ∑ i, (d i).size

/-- A conventional original-input length, including all weights and digits. -/
def inputBits (d a : Fin m → ℕ) : ℕ := m + digitBits d + (∑ i, (a i).size) + 1

theorem digitBits_le_inputBits (d a : Fin m → ℕ) : digitBits d ≤ inputBits d a := by
  unfold inputBits
  omega

theorem population_le_pow_digitBits (d : Fin m → ℕ) : boxPopulation d ≤ 2 ^ digitBits d := by
  unfold boxPopulation digitBits
  calc
    (∏ i, d i) ≤ ∏ i, 2 ^ (d i).size :=
      Finset.prod_le_prod (fun i _ => (Nat.lt_size_self _).le)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- Even before the stability estimate, the visible deviation is below twice
original population under the strict integer promise. -/
theorem visible_lt_twice_population (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    visible d a < 2 * boxPopulation d := by
  have hc := visible_cast d a hd ha hpess
  have ht := deviation_trivial_bound (orderedD d a) (orderedA d a)
    (fun i => le_trans (by decide) (hd (ordering d a i)))
  change A (orderedD d a) (orderedA d a) ≤ _ at ht
  rw [span_permutation, population_permutation, ← hc] at ht
  omega

def kernelPopulation (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) : ℕ :=
  Fintype.card (PESS.KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape)

theorem kernelPopulation_small (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    kernelPopulation d a hd ha hpess < 16 * visible d a := by
  have h := (integer_kernel_correct d a hd ha hpess).2.2.1
  rw [← visible_cast d a hd ha hpess] at h
  exact_mod_cast h

theorem kernelPopulation_lt_original_scale (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    kernelPopulation d a hd ha hpess < 32 * boxPopulation d := by
  have h := kernelPopulation_small d a hd ha hpess
  have hv := visible_lt_twice_population d a hd ha hpess
  omega

theorem kernelDescription_population (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d) :
    boxPopulation (PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess).radix =
      kernelPopulation d a hd ha hpess :=
  PESS.ModularProductSolver.population _

/-- The dyadic guess count of the *constructed* kernel is bounded in terms
of the binary lengths of the original digit bounds, not their values. -/
theorem kernel_guess_count (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    Nat.log2 (PESS.ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) + 2 ≤
      digitBits d + 7 := by
  let M := kernelPopulation d a hd ha hpess
  have hM : M < 32 * boxPopulation d := kernelPopulation_lt_original_scale d a hd ha hpess
  have hN := population_le_pow_digitBits d
  have hpow : M < 2 ^ (digitBits d + 5) := by
    rw [pow_add]
    norm_num
    nlinarith
  have hceil : PESS.ModularBoxSchedule.threshold M S ≤ M := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < S)).mpr
    nlinarith
  change Nat.log2 (PESS.ModularBoxSchedule.threshold M S) + 2 ≤ digitBits d + 7
  by_cases hz : PESS.ModularBoxSchedule.threshold M S = 0
  · simp only [hz, Nat.log2_zero]
    omega
  · have hl := (Nat.log2_lt hz).mpr (hceil.trans_lt hpow)
    omega

/-- The actual finite-precision Fourier and compact witness iteration counter
on the kernel branch. Enumeration executes no quantum iterations. -/
def kernelSmallIterations (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : ℕ :=
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  if hSM : S < boxPopulation D.radix then
    PESS.QuantumNumericBoxSchedule.iterationBudget D.radix D.positive S hS hSM
  else 0

/-- Quarter-tradeoff estimate for the actual small-kernel primitive schedule.
Its only premises are the original promise, the chosen budget, and the
literal branch comparison. -/
theorem kernelSmallIterations_bound (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : visible d a * S ≤ H * boxPopulation d) :
    (kernelSmallIterations d a hd ha hpess S hS : ℝ) ≤
      419692544 * (digitBits d + 7 : ℕ) * (Real.sqrt (boxPopulation d) / S) := by
  let D := PESS.IntegerAlgorithm.kernelDescription d a hd ha hpess
  let M := kernelPopulation d a hd ha hpess
  have hpop : boxPopulation D.radix = M := kernelDescription_population d a hd ha hpess
  have hlog := kernel_guess_count d a hd ha hpess S hS
  have hsize : (M : ℝ) ≤ 16 * (visible d a : ℝ) := by
    exact_mod_cast (kernelPopulation_small d a hd ha hpess).le
  have hscale := kernel_runtime_bound (visible d a : ℝ) (boxPopulation d : ℝ) (S : ℝ) (M : ℝ)
    (by positivity) (by exact_mod_cast (show 0 < S by omega)) (by positivity)
    (by exact_mod_cast hquarter) (by exact_mod_cast hbranch) hsize
  have hroot : Real.sqrt ((M : ℝ) / S) ≤ 1601 * (Real.sqrt (boxPopulation d) / S) := by
    have hs : (0 : ℝ) ≤ S := by positivity
    linarith
  unfold kernelSmallIterations
  dsimp only
  split_ifs with hSM
  · have hit := PESS.QuantumNumericBoxSchedule.iterationBudget_bound D.radix D.positive S hS hSM
    rw [hpop] at hit
    have hlogr : ((Nat.log2 (PESS.ModularBoxSchedule.threshold M S) + 2 : ℕ) : ℝ) ≤
        (digitBits d + 7 : ℕ) := by exact_mod_cast hlog
    have hmul := mul_le_mul hlogr hroot (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ (digitBits d + 7 : ℕ))
    have hscale' := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 262144)
    nlinarith only [hit, hscale']
  · simp only [Nat.cast_zero]
    positivity

/-- The same proved counter estimate stated using the complete original
binary input length. -/
theorem kernelSmallIterations_input_bound (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : visible d a * S ≤ H * boxPopulation d) :
    (kernelSmallIterations d a hd ha hpess S hS : ℝ) ≤
      419692544 * (inputBits d a + 7 : ℕ) * (Real.sqrt (boxPopulation d) / S) := by
  apply (kernelSmallIterations_bound d a hd ha hpess S hS hquarter hbranch).trans
  have h := digitBits_le_inputBits d a
  have hr : ((digitBits d + 7 : ℕ) : ℝ) ≤ (inputBits d a + 7 : ℕ) := by exact_mod_cast (Nat.add_le_add_right h 7)
  gcongr

end PESS.MainResourceBounds
