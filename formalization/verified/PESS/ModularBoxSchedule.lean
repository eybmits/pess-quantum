module

public import PESS.CompactBoxSplit
public import PESS.ModularCompactSchedule

@[expose] public section

namespace PESS.ModularBoxSchedule

open scoped BigOperators
open PESS.CarryCore PESS.KernelDomain PESS.StabilityProfile PESS.CompactBoxSplit
open PESS.DenseBin PESS.DenseAlgorithmLaw

variable {m q : ℕ} [NeZero q]

/-- Exact integer coding for binary lookup of a cyclic residue. -/
def code (z : ZMod q) : ℤ := z.val

theorem code_injective : Function.Injective (code (q := q)) := by
  intro x y h
  apply ZMod.val_injective
  change (x.val : ℤ) = (y.val : ℤ) at h
  exact_mod_cast h

/-- Compact small-excess sampling on an actual weighted digit box. The split,
partial decoder, complete left array, and zero-right embedding are computed
here; none is a caller-supplied access oracle. -/
noncomputable def smallLaw (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) : Law (Option (DigitBox d × DigitBox d)) :=
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  PESS.ModularCompactSchedule.smallLaw (split d a c.index c.lowSize c.positive)
    code (leftInputs d c.index c.lowSize)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta

theorem smallLaw_support (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) (xy : DigitBox d × DigitBox d)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ value a xy.1.val = value a xy.2.val)) :
    (smallLaw d a hd S hS hSN Delta).weight (some xy) = 0 := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  exact PESS.ModularCompactSchedule.smallLaw_support (split d a c.index c.lowSize c.positive)
    code code_injective (leftInputs d c.index c.lowSize)
    (zeroRight d hd c.index c.lowSize) (includeLow d c.index c.lowSize hd c.withinDigit)
    (embed_encode d hd c.index c.lowSize c.positive c.withinDigit)
    (leftInputs_nodup d c.index c.lowSize) Delta xy hinvalid

theorem smallLaw_success (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (hd : ∀j, 1 ≤ d j) (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d)
    (Delta : ℕ) (hq : q < boxPopulation d)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity
      (fun x : DigitBox d => value a x.val)) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (smallLaw d a hd S hS hSN Delta) := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  apply PESS.ModularCompactSchedule.smallLaw_success (split d a c.index c.lowSize c.positive)
    code code_injective (leftInputs d c.index c.lowSize) (leftInputs_complete d c.index c.lowSize)
    (includeLow d c.index c.lowSize hd c.withinDigit) Delta
  · simpa only [PESS.KernelDomain.digitBox_card] using hq
  · exact hF

def threshold (N S : ℕ) := N ⌈/⌉ S

theorem threshold_pos (N S : ℕ) (hN : 0 < N) (hS : 0 < S) : 0 < threshold N S := by
  have h : N ≤ S * threshold N S := (ceilDiv_le_iff_le_mul hS).mp le_rfl
  by_contra hn
  have hz : threshold N S = 0 := by omega
  rw [hz, Nat.mul_zero] at h
  omega

theorem threshold_size (N S : ℕ) (hS : 0 < S) (hSN : S ≤ N) :
    S * threshold N S ≤ 2 * N := by
  have h := Nat.div_mul_le_self (N + S - 1) S
  change S * ((N + S - 1) / S) ≤ 2 * N
  rw [Nat.mul_comm]
  exact h.trans (by omega)

/-- The exact primitive-iteration counter for the small-excess branch. -/
def iterationBudget (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) : ℕ :=
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  PESS.ModularCompactSchedule.iterationBudget (R := Right d c.index c.lowSize)
    (threshold (boxPopulation d) S)

/-- Actual compact tables and actual search caps give the modular square-root
tradeoff at the primitive-call level, with only an explicit logarithmic factor. -/
theorem iterationBudget_bound (d : Fin m → ℕ) (hd : ∀j, 1 ≤ d j)
    (S : ℕ) (hS : 1 ≤ S) (hSN : S < boxPopulation d) :
    (iterationBudget d hd S hS hSN : ℝ) ≤
      131072 * (Nat.log2 (threshold (boxPopulation d) S) + 2 : ℕ) *
        Real.sqrt ((boxPopulation d : ℝ) / S) := by
  let c := choose d hd S hS hSN
  let : Nonempty (Right d c.index c.lowSize) := ⟨zeroRight d hd c.index c.lowSize⟩
  let Delta := threshold (boxPopulation d) S
  have hN : 0 < boxPopulation d := by omega
  have hSp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hDp : 0 < Delta := threshold_pos _ _ hN (by omega)
  have hc := PESS.ModularCompactSchedule.iterationBudget_bound (R := Right d c.index c.lowSize) Delta hDp
  have hright := (chosen_sizes d hd S hS hSN).2
  have hD := threshold_size (boxPopulation d) S (by omega) hSN.le
  have hrq : (Fintype.card (Right d c.index c.lowSize) : ℝ) ≤ 4 * ((boxPopulation d : ℝ) / S) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hSp).mpr
    have hz : (S : ℝ) * Fintype.card (Right d c.index c.lowSize) < 4 * (boxPopulation d : ℝ) := by exact_mod_cast hright
    nlinarith
  have hdq : (Delta : ℝ) ≤ 2 * ((boxPopulation d : ℝ) / S) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hSp).mpr
    have hz : (S : ℝ) * Delta ≤ 2 * (boxPopulation d : ℝ) := by exact_mod_cast hD
    nlinarith
  have hQ : 0 ≤ (boxPopulation d : ℝ) / S := by positivity
  have hQs := Real.sq_sqrt hQ
  have hDs := Real.sq_sqrt (show (0 : ℝ) ≤ Delta by positivity)
  have hRs := Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card (Right d c.index c.lowSize) by positivity)
  have hDr : Real.sqrt Delta ≤ 2 * Real.sqrt ((boxPopulation d : ℝ) / S) := by
    nlinarith [Real.sqrt_nonneg Delta, Real.sqrt_nonneg ((boxPopulation d : ℝ) / S)]
  have hRr : Real.sqrt (Fintype.card (Right d c.index c.lowSize)) ≤
      2 * Real.sqrt ((boxPopulation d : ℝ) / S) := by
    nlinarith [Real.sqrt_nonneg (Fintype.card (Right d c.index c.lowSize)), Real.sqrt_nonneg ((boxPopulation d : ℝ) / S)]
  change (PESS.ModularCompactSchedule.iterationBudget (R := Right d c.index c.lowSize) Delta : ℝ) ≤ _
  have hsum := add_le_add hDr hRr
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ) ≤ 32768 * (Nat.log2 Delta + 2 : ℕ) by positivity)
  change _ ≤ 131072 * (Nat.log2 Delta + 2 : ℕ) * Real.sqrt ((boxPopulation d : ℝ) / S)
  nlinarith

end PESS.ModularBoxSchedule
