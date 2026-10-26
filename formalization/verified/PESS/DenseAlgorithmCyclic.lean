module
public import PESS.CountingCyclic
public import PESS.CountingBitSplit
public import PESS.AlgorithmComposition

@[expose] public section

/-!
# Actual dense solver for cyclic bit-additive boxes

This endpoint constructs the bounded integer representative, appends its
explicit q-multiple digit, invokes the complete integer dense procedure,
and projects every returned witness to the original numerical digit box.
Its only success premises concern the actual input excess and the supplied
integer threshold. All guesses retain unconditional witness validity.
-/

namespace PESS.DenseAlgorithmCyclic

open PESS.CountingDigits PESS.CountingEncoding PESS.CountingBox
open PESS.CountingCyclic PESS.DenseAlgorithmLaw PESS.CarryCore
open PESS.AlgorithmComposition

variable {q : ℕ} [NeZero q]

abbrev Original (digits : List (List (Place q))) := Box (CountingBox.bounds digits)

def modularKey (digits : List (List (Place q))) (x : Original digits) : ZMod q :=
  numericKey digits (toList x)

omit [NeZero q] in
theorem paddingHeight_pos (digits : List (List (Place q))) : 0 < paddingHeight digits := by
  unfold paddingHeight liftLevels
  positivity

theorem padded_budget_lt (digits : List (List (Place q))) (S : ℕ)
    (hS : S < Fintype.card (Original digits)) :
    2 * S < Fintype.card (PESS.CountingBitAdditive.InputBox
      (augmentedProgram digits (paddingHeight digits))) := by
  rw [augmented_population digits _ (paddingHeight_pos digits)]
  have hH : 2 ≤ paddingHeight digits := by unfold paddingHeight liftLevels; omega
  nlinarith

/-- A complete, explicit cyclic dense collision algorithm. -/
noncomputable def solver (digits : List (List (Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (Original digits)) :
    PESS.DenseBin.Law (Option (Original digits × Original digits)) :=
  push
    (PESS.CountingBitSplit.denseSolver
      (augmentedProgram digits (paddingHeight digits)) (2 * S) (paddingExcess digits Δ)
      (by omega) (padded_budget_lt digits S hSN))
    (fun xy => (project digits (paddingHeight digits) (paddingHeight_pos digits) xy.1,
      project digits (paddingHeight digits) (paddingHeight_pos digits) xy.2))

theorem solver_success_eq (digits : List (List (Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (Original digits)) :
    success (solver digits S Δ hS hSN) =
      success (PESS.CountingBitSplit.denseSolver
        (augmentedProgram digits (paddingHeight digits)) (2 * S) (paddingExcess digits Δ)
        (by omega) (padded_budget_lt digits S hSN)) := push_success _ _

/-- The fixed computed threshold succeeds with probability at least two thirds. -/
theorem solver_success (digits : List (List (Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (Original digits))
    (hΔ : 0 < Δ) (hdense : Fintype.card (Original digits) ≤ S * Δ)
    (hF : Δ ≤ totalExcess (modularKey digits)) :
    (2 : ℝ) / 3 ≤ success (solver digits S Δ hS hSN) := by
  rw [solver_success_eq]
  have hp := padding_promises digits S Δ (by omega) hΔ hdense hF
  apply PESS.CountingBitSplit.denseSolver_success _ _ _ _ _ hp.2.1 hp.2.2.1
  simpa only [totalExcess, excess, Finset.card_univ] using hp.2.2.2

/-- Neither a wrong threshold nor a failed probabilistic promise can produce a false witness. -/
theorem solver_support (digits : List (List (Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (Original digits))
    (xy : Original digits × Original digits)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ modularKey digits xy.1 = modularKey digits xy.2)) :
    (solver digits S Δ hS hSN).weight (some xy) = 0 := by
  unfold solver
  apply push_support _ _
    (fun uv => uv.1 ≠ uv.2 ∧
      PESS.CountingBitAdditive.key (augmentedProgram digits (paddingHeight digits)) uv.1 =
      PESS.CountingBitAdditive.key (augmentedProgram digits (paddingHeight digits)) uv.2)
    (fun uv => uv.1 ≠ uv.2 ∧ modularKey digits uv.1 = modularKey digits uv.2)
    (PESS.CountingBitSplit.denseSolver_support _ _ _ _ _)
    (fun uv h => project_collision digits _ (paddingHeight_pos digits) uv.1 uv.2 h.1 h.2)
    xy hbad

end PESS.DenseAlgorithmCyclic
