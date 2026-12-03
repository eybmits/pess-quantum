module

public import PESS.NativeNumericSchedule
public import PESS.CompactHybridSearch

@[expose] public section

/-!
# Native numerical sampling with the complete finite-word witness searches

Both compact searches use the explicit mixed-radix decoder and the complete
finite-word predicate, including the boundary and exclusion checks. The
same retained dictionary is shared by every guess and retry. This module
propagates the exact measured-law refinement through that control flow.
-/

namespace PESS.NativeCompactSchedule

open CarryCore KernelDomain StabilityProfile CompactBoxSplit
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀ j, 1 ≤ d j)

section FixedSplit

variable (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h))

noncomputable def attempt (B : ℕ) : Law (Option (DigitBox d × DigitBox d)) :=
  bindLaw (NativeNumericSource.residueLaw d a B) (fun o => match o with
    | none => pureLaw none
    | some target => CompactHybridSearch.targetLaw d a i h hh table target hd)

theorem attempt_refines (B : ℕ) :
    attempt d a hd i h hh table B =
      NativeNumericSchedule.attempt d a (split d a i h hh) ModularBoxSchedule.code table B := by
  simp only [attempt, NativeNumericSchedule.attempt, CompactHybridSearch.targetLaw_refines]
  rfl

noncomputable def schedule : List ℕ → Law (Option (DigitBox d × DigitBox d))
  | [] => failLaw
  | B :: bs => thenLaw (retryLaw (attempt d a hd i h hh table B) 1024) (schedule bs)

theorem schedule_refines (bs : List ℕ) :
    schedule d a hd i h hh table bs =
      NativeNumericSchedule.schedule d a (split d a i h hh) ModularBoxSchedule.code table bs := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
      simp only [schedule, NativeNumericSchedule.schedule, attempt_refines, ih]

end FixedSplit

noncomputable def smallLaw (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : Law (Option (DigitBox d × DigitBox d)) :=
  let c := choose d hd S hS hSN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let table := CompactDictionary.prepared (split d a c.index c.lowSize c.positive)
    ModularBoxSchedule.code (leftInputs d c.index c.lowSize)
  match table.collision with
  | none => schedule d a hd c.index c.lowSize c.positive table (guessSchedule Delta)
  | some lr => pureLaw (some
      (includeLow d c.index c.lowSize hd c.withinDigit lr.1,
       includeLow d c.index c.lowSize hd c.withinDigit lr.2))

theorem smallLaw_refines (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) (Delta : ℕ) :
    smallLaw d a hd S hS hSN Delta = NativeNumericBoxSchedule.smallLaw d a hd S hS hSN Delta := by
  let c := choose d hd S hS hSN
  letI : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let table := CompactDictionary.prepared (split d a c.index c.lowSize c.positive)
    ModularBoxSchedule.code (leftInputs d c.index c.lowSize)
  change (match table.collision with
    | none => schedule d a hd c.index c.lowSize c.positive table (guessSchedule Delta)
    | some lr => pureLaw (some (includeLow d c.index c.lowSize hd c.withinDigit lr.1,
        includeLow d c.index c.lowSize hd c.withinDigit lr.2))) =
    NativeNumericSchedule.smallLaw d a (split d a c.index c.lowSize c.positive)
      ModularBoxSchedule.code (leftInputs d c.index c.lowSize)
      (includeLow d c.index c.lowSize hd c.withinDigit) Delta
  cases hc : table.collision with
  | none =>
      simp only [hc, NativeNumericSchedule.smallLaw,
        show (CompactDictionary.prepared (split d a c.index c.lowSize c.positive)
          ModularBoxSchedule.code (leftInputs d c.index c.lowSize)).collision = none from hc]
      exact schedule_refines d a hd c.index c.lowSize c.positive table _
  | some lr =>
      simp only [hc, NativeNumericSchedule.smallLaw,
        show (CompactDictionary.prepared (split d a c.index c.lowSize c.positive)
          ModularBoxSchedule.code (leftInputs d c.index c.lowSize)).collision = some lr from hc]

/-- All input-dependent coefficient and compact witness computations occur
in the implemented law. Its probability distribution is exactly the one
used by the numerical success theorem. -/
theorem smallLaw_correct (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) (Delta : ℕ) :
    smallLaw d a hd S hS hSN Delta = QuantumNumericBoxSchedule.smallLaw d a hd S hS hSN Delta := by
  rw [smallLaw_refines, NativeNumericBoxSchedule.smallLaw_correct]

end PESS.NativeCompactSchedule
