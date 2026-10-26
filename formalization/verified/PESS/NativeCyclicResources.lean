module

public import PESS.DenseHybridSpace
public import PESS.ClassicalCyclicProgram
public import PESS.KernelDenseResources

@[expose] public section

/-! Native work/space of cyclic padding, normalized to original kernel inputs. -/

namespace PESS.NativeCyclicResources

open CountingDigits CountingEncoding CountingCyclic CountingBitAdditive HybridExecution
open CoreProductEncoding MainResourceBounds StabilityFourier StabilityProfile StabilityDispatch
open StabilityReductions StabilityBranchBudget

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {q : ℕ} [NeZero q]

theorem cyclicRun_overhead (digits : List (List (Place q))) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) :
    (DenseHybridRun.cyclicRun digits S Δ hS hSN).Overhead
      (DenseHybridResources.factor (augmentedProgram digits (paddingHeight digits))) :=
  HybridExecution.Execution.mapped_overhead _ _ _
    (DenseHybridResources.run_overhead _ (2 * S) (paddingExcess digits Δ) (by omega)
      (DenseAlgorithmCyclic.padded_budget_lt digits S hSN))

theorem cyclicRun_workBound (digits : List (List (Place q))) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) (hΔ : 0 < Δ)
    (hdense : Fintype.card (DenseAlgorithmCyclic.Original digits) ≤ S * Δ) :
    (DenseHybridRun.cyclicRun digits S Δ hS hSN).WorkBound
      ((DenseHybridResources.factor (augmentedProgram digits (paddingHeight digits)) : ℝ) *
        (4398046511104 * (paddingHeight digits : ℝ) *
          (DenseWholeCost.inputWidth (augmentedProgram digits (paddingHeight digits)) : ℝ) ^ 6 *
          ((S : ℝ) + (Fintype.card (DenseAlgorithmCyclic.Original digits) : ℝ) / (S * Real.sqrt Δ)))) := by
  apply HybridExecution.Execution.overhead_workBound _ _ _ (by positivity) (cyclicRun_overhead digits S Δ hS hSN)
  rw [DenseHybridRun.cyclicRun_flow]
  exact DenseWholeCost.cyclicRun_bounded digits S Δ hS hSN hΔ hdense

theorem cyclicRun_space (digits : List (List (Place q))) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (DenseAlgorithmCyclic.Original digits)) :
    (DenseHybridRun.cyclicRun digits S Δ hS hSN).SpaceBound
      (DenseHybridSpace.bits (augmentedProgram digits (paddingHeight digits)))
      (DenseHybridSpace.records (augmentedProgram digits (paddingHeight digits)) (2 * S)) :=
  DenseHybridSpace.run_space _ (2 * S) (paddingExcess digits Δ) (by omega)
    (DenseAlgorithmCyclic.padded_budget_lt digits S hSN)

variable {m : ℕ}

def kernelProgram (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) : Program :=
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let digits := ModularProductSolver.digits (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
    (IntegerAlgorithm.kernelDescription d a hd ha hpess)
  augmentedProgram digits (paddingHeight digits)

theorem kernel_programWidth (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    DenseHybridResources.width (kernelProgram d a hd ha hpess) ≤ 10 * (inputBits d a + 10) := by
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let digits := ModularProductSolver.digits (q := q) D
  have hb := CyclicResourceWidths.kernel_bits (q := q) d a hd ha hpess
  have hW := CyclicResourceWidths.padded_inputWidth digits (digitBits d + 5)
    (NumericSamplerResources.kernel_modulus_power d a hd ha hpess)
  have hm := NumericSamplerResources.kernel_dimension d a hd ha hpess
  have hlen : (augmentedProgram digits (paddingHeight digits)).length = m + 1 := by
    simp only [augmentedProgram, representative, List.length_append, List.length_cons,
      List.length_nil, List.length_map, digits, ClassicalCyclicProgram.digits_length]
    simpa only [D] using congrArg (· + 1) hm
  have hdim : m ≤ inputBits d a := by unfold inputBits; omega
  have hi := digitBits_le_inputBits d a
  change bitLength digits ≤ inputBits d a + 5 at hb
  change DenseWholeCost.inputWidth (augmentedProgram digits (paddingHeight digits)) +
    (augmentedProgram digits (paddingHeight digits)).length ≤ _
  rw [hlen]
  omega

theorem kernel_factor (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    DenseHybridResources.factor (kernelProgram d a hd ha hpess) ≤
      68719476736000 * (inputBits d a + 10) ^ 3 := by
  have h := Nat.pow_le_pow_left (kernel_programWidth d a hd ha hpess) 3
  unfold DenseHybridResources.factor
  rw [mul_pow] at h
  norm_num at h
  nlinarith only [h]

theorem kernel_construct (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (ClassicalCyclicProgram.construct (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
      (IntegerAlgorithm.kernelDescription d a hd ha hpess)).2 ≤ 4096 * (inputBits d a + 10) ^ 3 := by
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  have hb := CyclicResourceWidths.kernel_bits (q := IntegerAlgorithm.kernelModulus d a hd ha hpess) d a hd ha hpess
  have hm := NumericSamplerResources.kernel_dimension d a hd ha hpess
  have hdim : m ≤ inputBits d a := by unfold inputBits; omega
  have h := ClassicalCyclicProgram.construct_cost (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
    (IntegerAlgorithm.kernelDescription d a hd ha hpess)
  have hl : bitLength (ModularProductSolver.digits (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
      (IntegerAlgorithm.kernelDescription d a hd ha hpess)) +
      (IntegerAlgorithm.kernelDescription d a hd ha hpess).dimension + 3 ≤ 2 * (inputBits d a + 10) := by omega
  have hp := Nat.pow_le_pow_left hl 3
  rw [mul_pow] at hp
  norm_num at hp
  nlinarith only [h, hp]

theorem kernel_bits (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    DenseHybridSpace.bits (kernelProgram d a hd ha hpess) ≤
      1099511627776000 * (inputBits d a + 10) ^ 3 := by
  have h := Nat.pow_le_pow_left (kernel_programWidth d a hd ha hpess) 3
  unfold DenseHybridSpace.bits
  rw [mul_pow] at h
  norm_num at h
  nlinarith only [h]

theorem kernel_records (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) (S : ℕ) :
    DenseHybridSpace.records (kernelProgram d a hd ha hpess) (2 * S) ≤
      2305843009213693952000000 * S * (inputBits d a + 10) ^ 6 := by
  have h := Nat.pow_le_pow_left (kernel_programWidth d a hd ha hpess) 6
  have hm := Nat.mul_le_mul_left (1152921504606846976 * (2 * S)) h
  unfold DenseHybridSpace.records
  nlinarith only [hm]

end PESS.NativeCyclicResources
