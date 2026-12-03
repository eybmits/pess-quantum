module

public import PESS.QuantumNumericSchedule
public import PESS.ModularBoxSchedule
public import PESS.MixedRadix

@[expose] public section

/-!
# Fully numerical small-excess solver on an actual bounded digit box

This is the finite-precision replacement for `ModularBoxSchedule.smallLaw`.
It has the same correctness interface and constructs the same concrete
compact split; its source is the executable rational Fourier evaluator.
-/

namespace PESS.QuantumNumericBoxSchedule

open scoped BigOperators
open CarryCore KernelDomain StabilityProfile CompactBoxSplit
open DenseBin DenseAlgorithmLaw
open ModularBoxSchedule (code code_injective threshold)

variable {m q : ℕ} [NeZero q]

/-- The actual product encoding preserves the ordinary weighted sum. -/
theorem boxKey_equiv (d : Fin m → ℕ) (a : Fin m → ZMod q) (x : DigitBox d) :
    value a x.val = ExcessFourier.boxSum d a (MixedRadix.digitEquiv d x) := by
  change (∑ j, x.val j • a j) = ∑ j, a j * (x.val j : ZMod q)
  simp only [nsmul_eq_mul, mul_comm]

/-- All table construction, coefficient evaluation, precision selection,
quantum measurement, and compact witness recovery are instantiated. -/
noncomputable def smallLaw (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : Law (Option (DigitBox d × DigitBox d)) :=
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  QuantumNumericSchedule.smallLaw d a (split d a c.index c.lowSize c.positive)
    code (leftInputs d c.index c.lowSize)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta

theorem smallLaw_support (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) (xy : DigitBox d × DigitBox d)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ value a xy.1.val = value a xy.2.val)) :
    (smallLaw d a hd S hS hSN Delta).weight (some xy) = 0 := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  exact QuantumNumericSchedule.smallLaw_support d a (split d a c.index c.lowSize c.positive)
    code code_injective (leftInputs d c.index c.lowSize)
    (zeroRight d hd c.index c.lowSize) (includeLow d c.index c.lowSize hd c.withinDigit)
    (embed_encode d hd c.index c.lowSize c.positive c.withinDigit)
    (leftInputs_nodup d c.index c.lowSize) Delta xy hbad

/-- No caller-supplied amplitude approximation, Fourier transform, or
witness oracle occurs among this theorem's assumptions. -/
theorem smallLaw_success (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀ j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) (hq : q < boxPopulation d)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity
      (fun x : DigitBox d => value a x.val)) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (smallLaw d a hd S hS hSN Delta) := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  apply QuantumNumericSchedule.smallLaw_success d a (split d a c.index c.lowSize c.positive)
    code code_injective (leftInputs d c.index c.lowSize) (leftInputs_complete d c.index c.lowSize)
    (MixedRadix.digitEquiv d) (boxKey_equiv d a)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta
  · simpa only [KernelDomain.digitBox_card] using hq
  · exact hF

/-- Counts the actual repeated primitive iterations, including both compact
witness searches. Arithmetic/circuit costs are accounted for separately. -/
def iterationBudget (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) : ℕ :=
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  QuantumNumericSchedule.iterationBudget (R := Right d c.index c.lowSize)
    (threshold (boxPopulation d) S)

theorem iterationBudget_twice (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    iterationBudget d hd S hS hSN = 2 * ModularBoxSchedule.iterationBudget d hd S hS hSN := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  change QuantumNumericSchedule.iterationBudget (R := Right d c.index c.lowSize) _ =
    2 * ModularCompactSchedule.iterationBudget (R := Right d c.index c.lowSize) _
  exact QuantumNumericSchedule.iterationBudget_twice _

theorem iterationBudget_bound (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    (iterationBudget d hd S hS hSN : ℝ) ≤
      262144 * (Nat.log2 (threshold (boxPopulation d) S) + 2 : ℕ) *
        Real.sqrt ((boxPopulation d : ℝ) / S) := by
  rw [iterationBudget_twice, Nat.cast_mul, Nat.cast_ofNat]
  have h := ModularBoxSchedule.iterationBudget_bound d hd S hS hSN
  linarith

end PESS.QuantumNumericBoxSchedule
