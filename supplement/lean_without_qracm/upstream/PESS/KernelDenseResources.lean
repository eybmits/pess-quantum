module

public import PESS.CyclicResourceWidths

@[expose] public section

/-!
# The actual dense execution inside the small-kernel branch

The modular solver tries both excess regimes. Consequently its cyclic dense
stage must be counted even when the Fourier stage is expected to succeed.
The bound here includes every history of that dense stage, including the
literal cyclic padding, sieve, sampling, failed bins and early stops.
The counted events are the word/decoder macros of `DenseWholeCost`.
-/

namespace PESS.KernelDenseResources

set_option maxHeartbeats 1600000

attribute [local irreducible] DenseAlgorithmEndToEnd.cyclicRun DenseAlgorithmEndToEnd.run

open scoped BigOperators
open CarryCore CoreProductEncoding DenseBin DenseAlgorithmLaw DenseAlgorithmExecution
open StabilityFourier StabilityProfile StabilityDispatch StabilityReductions StabilityBranchBudget
open MainResourceBounds CountingCyclic CountingDigits CountingEncoding

theorem dense_scale (M S D : ℕ) (hS : 0 < S) (hD : 0 < D) (h : M ≤ S * D) :
    (M : ℝ) / (S * Real.sqrt D) ≤ Real.sqrt ((M : ℝ) / S) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hcast : (M : ℝ) ≤ (S : ℝ) * D := by exact_mod_cast h
  have hq : (M : ℝ) / S ≤ D := (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hcast)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) / S by positivity)
  have hroot := Real.sqrt_le_sqrt hq
  rw [div_mul_eq_div_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith [Real.sqrt_nonneg ((M : ℝ) / S)]

section Generic

variable {q : ℕ} [NeZero q]
variable {X : Type} [Fintype X] [DecidableEq X] {f : X → ℤ}

noncomputable def denseRun (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Execution (Option (X × X)) :=
  (DenseAlgorithmEndToEnd.cyclicRun (ModularProductSolver.digits (q := q) D) S Delta hS
    (by simpa only [ModularProductSolver.cyclic_card] using hSN)).mapped
    (Option.map (fun xy => ((ModularProductSolver.cyclicEquiv (q := q) D).symm xy.1,
      (ModularProductSolver.cyclicEquiv (q := q) D).symm xy.2)))

theorem denseRun_output (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) :
    (denseRun (q := q) D S Delta hS hSN).output = ModularProductSolver.dense (q := q) D S Delta hS hSN := by
  rw [denseRun, Execution.mapped_output, DenseAlgorithmEndToEnd.cyclicRun_output]
  rfl

end Generic

variable {m : ℕ}

noncomputable def kernelDenseRun (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Execution (Option (DigitBox d × DigitBox d)) :=
  if hSM : S < kernelPopulation d a hd ha hpess then
    letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
      ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
    (denseRun (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
      (IntegerAlgorithm.kernelDescription d a hd ha hpess) S
      (ModularBoxSchedule.threshold (kernelPopulation d a hd ha hpess) S) hS hSM).mapped
      (Option.map (IntegerAlgorithm.recoverKernel d a hd ha hpess))
  else Execution.atom QuantumUniformSolver.failLaw []

/-- Original-input bound for the dense part of the kernel solver, regardless
of whether an earlier sampler succeeds or a selected bin is rejected. -/
theorem kernelDenseRun_bounded (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (hquarter : S ^ 4 ≤ boxPopulation d)
    (hbranch : visible d a * S ≤ H * boxPopulation d) :
    (kernelDenseRun d a hd ha hpess S hS).Bounded
      ((2 * 1601 * 4398046511104 * 9 ^ 6 : ℝ) * (inputBits d a + 10 : ℕ) ^ 7 *
        (Real.sqrt (boxPopulation d) / S)) := by
  let M := kernelPopulation d a hd ha hpess
  let Delta := ModularBoxSchedule.threshold M S
  let D := IntegerAlgorithm.kernelDescription d a hd ha hpess
  let q := IntegerAlgorithm.kernelModulus d a hd ha hpess
  letI : NeZero q := ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  let digits := ModularProductSolver.digits (q := q) D
  have hcard : Fintype.card (DenseAlgorithmCyclic.Original digits) = M :=
    ModularProductSolver.cyclic_card (q := q) D
  have hM : 0 < M := by
    have h := IntegerAlgorithm.kernelModulus_lt d a hd ha hpess
    change q < M at h
    omega
  have hDelta : 0 < Delta := ModularBoxSchedule.threshold_pos M S hM (by omega : 0 < S)
  have hden : M ≤ S * Delta := (ceilDiv_le_iff_le_mul (by omega : 0 < S)).mp le_rfl
  have hbits := CyclicResourceWidths.kernel_bits (q := q) d a hd ha hpess
  change bitLength digits ≤ inputBits d a + 5 at hbits
  have hmod := NumericSamplerResources.kernel_modulus_power d a hd ha hpess
  have hW := CyclicResourceWidths.padded_inputWidth digits (digitBits d + 5) hmod
  have hI := digitBits_le_inputBits d a
  have hW' : DenseWholeCost.inputWidth (augmentedProgram digits (paddingHeight digits)) ≤
      9 * (inputBits d a + 10) := by omega
  have hH' : paddingHeight digits ≤ 2 * (inputBits d a + 10) := by
    unfold paddingHeight liftLevels
    omega
  have hsize : (M : ℝ) ≤ 16 * (visible d a : ℝ) := by
    exact_mod_cast (kernelPopulation_small d a hd ha hpess).le
  have hscale := kernel_runtime_bound (visible d a : ℝ) (boxPopulation d : ℝ) (S : ℝ) (M : ℝ)
    (by positivity) (by exact_mod_cast (show 0 < S by omega)) (by positivity)
    (by exact_mod_cast hquarter) (by exact_mod_cast hbranch) hsize
  have hterm := dense_scale M S Delta (by omega) hDelta hden
  have hscale' : (S : ℝ) + (M : ℝ) / (S * Real.sqrt Delta) ≤
      1601 * (Real.sqrt (boxPopulation d) / S) := by linarith
  have hscale'' : (S : ℝ) + (Fintype.card (DenseAlgorithmCyclic.Original digits) : ℝ) /
      (S * Real.sqrt Delta) ≤ 1601 * (Real.sqrt (boxPopulation d) / S) := by
    rw [hcard]
    exact hscale'
  unfold kernelDenseRun
  split_ifs with hSM
  · have hsm : S < Fintype.card (DenseAlgorithmCyclic.Original digits) := by rw [hcard]; exact hSM
    have hb := DenseWholeCost.cyclicRun_bounded digits S Delta hS hsm hDelta (by rw [hcard]; exact hden)
    intro history
    change (DenseAlgorithmEndToEnd.cyclicRun digits S Delta hS hsm).Bounded _ at hb
    have hwr : (DenseWholeCost.inputWidth (augmentedProgram digits (paddingHeight digits)) : ℝ) ≤
        9 * (inputBits d a + 10 : ℕ) := by exact_mod_cast hW'
    have hhr : (paddingHeight digits : ℝ) ≤ 2 * (inputBits d a + 10 : ℕ) := by exact_mod_cast hH'
    apply (hb history).trans
    calc
      _ ≤ 4398046511104 * (2 * (inputBits d a + 10 : ℕ)) *
          (9 * (inputBits d a + 10 : ℕ)) ^ 6 *
          (1601 * (Real.sqrt (boxPopulation d) / S)) := by gcongr
      _ = _ := by ring
  · intro history
    simp only [Execution.atom, DenseAlgorithmBinTrace.traceCount, List.map_nil,
      List.sum_nil, Nat.cast_zero]
    positivity

end PESS.KernelDenseResources
