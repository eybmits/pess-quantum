module

public import PESS.NativeCompactSchedule
public import PESS.IntegerAlgorithm

@[expose] public section

/-!
# Original-input solver with the concrete native numerical source

This replaces every numerical-source call by its compiled, clean-state
implementation and every compact witness predicate by its explicit finite-
word program, then propagates equality through the modular and integer
control flow. Dense predicates have a separate implementation refinement;
this module does not claim a complete native-runtime certificate.
-/

namespace PESS.NativeSourceSolver

open DenseBin DenseAlgorithmLaw AlgorithmComposition ProbabilisticControl
open CarryCore CoreProductEncoding StabilityProfile StabilityDispatch StabilityReductions
open StabilityFourier StabilityBranchBudget QuantumUniformSolver

section Modular

variable {q : ℕ} [NeZero q]
variable {X : Type*} [Fintype X] [DecidableEq X] {f : X → ℤ}

noncomputable def modularSmall (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) : Law (Option (X × X)) :=
  push (NativeCompactSchedule.smallLaw D.radix (fun i => (D.weight i : ZMod q)) D.positive
    S hS (by simpa only [ModularProductSolver.population] using hSN) Delta)
    (fun xy => (D.encode.symm xy.1, D.encode.symm xy.2))

theorem modularSmall_correct (D : Description X f) (S Delta : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card X) :
    modularSmall (q := q) D S Delta hS hSN = ModularProductSolver.small (q := q) D S Delta hS hSN := by
  rw [modularSmall, NativeCompactSchedule.smallLaw_correct]
  rfl

noncomputable def modularLaw (D : Description X f) (S : ℕ) (hS : 1 ≤ S) :
    Law (Option (X × X)) :=
  if hsmall : Fintype.card X ≤ S then ModularProductSolver.enumerate (q := q) D
  else
    let Delta := ModularBoxSchedule.threshold (Fintype.card X) S
    thenLaw (modularSmall (q := q) D S Delta hS (by omega))
      (ModularProductSolver.dense (q := q) D S Delta hS (by omega))

theorem modularLaw_correct (D : Description X f) (S : ℕ) (hS : 1 ≤ S) :
    modularLaw (q := q) D S hS = ModularProductSolver.solverLaw (q := q) D S hS := by
  unfold modularLaw ModularProductSolver.solverLaw
  split
  · rfl
  · simp only [modularSmall_correct]

end Modular

variable {m : ℕ}

noncomputable def kernelLaw (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  push (modularLaw (q := IntegerAlgorithm.kernelModulus d a hd ha hpess)
    (IntegerAlgorithm.kernelDescription d a hd ha hpess) S hS)
    (IntegerAlgorithm.recoverKernel d a hd ha hpess)

theorem kernelLaw_correct (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    kernelLaw d a hd ha hpess S hS = IntegerAlgorithm.kernelLaw d a hd ha hpess S hS := by
  letI : NeZero (IntegerAlgorithm.kernelModulus d a hd ha hpess) :=
    ⟨(IntegerAlgorithm.kernelModulus_pos d a hd ha hpess).ne'⟩
  simp only [kernelLaw, IntegerAlgorithm.kernelLaw, modularLaw_correct]

noncomputable def solverLaw (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  if visible d a * S ≤ H * boxPopulation d then kernelLaw d a hd ha hpess S hS
  else IntegerCoreSchedule.solverLaw d a hd ha hpess S hS

theorem solverLaw_eq (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    solverLaw d a hd ha hpess S hS = IntegerAlgorithm.solverLaw d a hd ha hpess S hS := by
  unfold solverLaw IntegerAlgorithm.solverLaw
  rw [kernelLaw_correct]

/-- The original-input output guarantee now uses the native numerical source
through every amplification, measured residue, retry and branch. -/
theorem solverLaw_correct (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i)
    (ha : ∀i, 0 < a i) (hpess : boxSpan d a + 1 < boxPopulation d)
    (S : ℕ) (hS : 1 ≤ S) :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ IntegerCoreSchedule.originalKey d a xy.1 =
      IntegerCoreSchedule.originalKey d a xy.2) →
      (solverLaw d a hd ha hpess S hS).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (solverLaw d a hd ha hpess S hS) := by
  rw [solverLaw_eq]
  exact IntegerAlgorithm.solverLaw_correct d a hd ha hpess S hS

end PESS.NativeSourceSolver
