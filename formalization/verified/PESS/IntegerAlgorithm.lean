module

public import PESS.IntegerCoreSchedule
public import PESS.ModularProductSolver

@[expose] public section

open scoped BigOperators

namespace PESS.IntegerAlgorithm

open PESS.CarryCore PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering
open PESS.StabilityReductions PESS.StabilityDispatch PESS.StabilityBranchBudget
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.AlgorithmComposition

variable {m : ℕ}

instance kernelInputDecidableEq (d : Fin m → ℕ) (s : PESS.KernelConstruction.Shape m) :
    DecidableEq (PESS.KernelConstruction.Input d s) := by
  cases s <;> infer_instance

def kernelModulus (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) : ℕ :=
  (kernel d a hd ha hpess).val.modulus.toNat

theorem kernelModulus_pos (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    0 < kernelModulus d a hd ha hpess := by
  have h := (kernel d a hd ha hpess).property.1
  unfold kernelModulus
  omega

theorem kernelModulus_cast (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    (kernelModulus d a hd ha hpess : ℤ) = (kernel d a hd ha hpess).val.modulus :=
  Int.toNat_of_nonneg (kernel d a hd ha hpess).property.1.le

theorem kernelModulus_lt (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :
    kernelModulus d a hd ha hpess <
      Fintype.card (PESS.KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape) := by
  have hh := (integer_kernel_correct d a hd ha hpess).2.1
  rw [← kernelModulus_cast d a hd ha hpess] at hh
  exact_mod_cast hh

def kernelDescription (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d) :=
  PESS.CoreProductEncoding.kernelDescription (orderedD d a) (orderedA d a)
    (fun h => le_trans (by decide) (hd (ordering d a h)))
    (kernel d a hd ha hpess).val (kernel d a hd ha hpess).property

def recoverKernel (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (xy : PESS.KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape ×
      PESS.KernelConstruction.Input (orderedD d a) (kernel d a hd ha hpess).val.shape) :
    DigitBox d × DigitBox d :=
  let pair := (kernel d a hd ha hpess).val.recover xy.1 xy.2
  (undoOrder d (ordering d a) pair.1, undoOrder d (ordering d a) pair.2)

/-- The actual small-kernel branch invokes the complete modular solver and
recovers the original weighted-digit witness. -/
noncomputable def kernelLaw (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  letI : NeZero (kernelModulus d a hd ha hpess) := ⟨(kernelModulus_pos d a hd ha hpess).ne'⟩
  push (PESS.ModularProductSolver.solverLaw (q := kernelModulus d a hd ha hpess)
    (kernelDescription d a hd ha hpess) S hS) (recoverKernel d a hd ha hpess)

theorem kernelLaw_support (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) (xy : DigitBox d × DigitBox d)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ PESS.IntegerCoreSchedule.originalKey d a xy.1 =
      PESS.IntegerCoreSchedule.originalKey d a xy.2)) :
    (kernelLaw d a hd ha hpess S hS).weight (some xy) = 0 := by
  let : NeZero (kernelModulus d a hd ha hpess) := ⟨(kernelModulus_pos d a hd ha hpess).ne'⟩
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧
      PESS.ModularProductSolver.modularKey (q := kernelModulus d a hd ha hpess)
        (PESS.KernelConstruction.key (orderedD d a) (orderedA d a) (kernel d a hd ha hpess).val.shape) z.1 =
      PESS.ModularProductSolver.modularKey (q := kernelModulus d a hd ha hpess)
        (PESS.KernelConstruction.key (orderedD d a) (orderedA d a) (kernel d a hd ha hpess).val.shape) z.2)
    (fun z => z.1 ≠ z.2 ∧ PESS.IntegerCoreSchedule.originalKey d a z.1 =
      PESS.IntegerCoreSchedule.originalKey d a z.2)
    (PESS.ModularProductSolver.solverLaw_support _ _ _)
  · intro z hz
    have hrem := (ZMod.intCast_eq_intCast_iff' _ _ (kernelModulus d a hd ha hpess)).mp hz.2
    rw [kernelModulus_cast] at hrem
    exact (integer_kernel_correct d a hd ha hpess).2.2.2 z.1 z.2 hz.1 hrem
  · exact hbad

theorem kernelLaw_success (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    (2 : ℝ) / 3 ≤ success (kernelLaw d a hd ha hpess S hS) := by
  let : NeZero (kernelModulus d a hd ha hpess) := ⟨(kernelModulus_pos d a hd ha hpess).ne'⟩
  rw [kernelLaw, push_success]
  exact PESS.ModularProductSolver.solverLaw_success _ _ _ (kernelModulus_lt d a hd ha hpess)

/-- The executed integer algorithm: constructive ordering, visible comparison,
and the concrete modular-kernel or signed-core schedule. -/
noncomputable def solverLaw (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  if visible d a * S ≤ H * boxPopulation d then kernelLaw d a hd ha hpess S hS
  else PESS.IntegerCoreSchedule.solverLaw d a hd ha hpess S hS

/-- Complete functional correctness of the actual structural and quantum-law
composition. Every output is an original collision; success is at least 2/3.
This statement does not by itself assert a gate-complexity bound. -/
theorem solverLaw_correct (d a : Fin m → ℕ) (hd : ∀h, 2 ≤ d h)
    (ha : ∀h, 0 < a h) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ PESS.IntegerCoreSchedule.originalKey d a xy.1 =
      PESS.IntegerCoreSchedule.originalKey d a xy.2) →
      (solverLaw d a hd ha hpess S hS).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (solverLaw d a hd ha hpess S hS) := by
  unfold solverLaw
  split_ifs with hbranch
  · exact ⟨kernelLaw_support d a hd ha hpess S hS, kernelLaw_success d a hd ha hpess S hS⟩
  · exact ⟨PESS.IntegerCoreSchedule.solverLaw_support d a hd ha hpess S hS,
      PESS.IntegerCoreSchedule.solverLaw_success d a hd ha hpess S hS (by omega)⟩

end PESS.IntegerAlgorithm
