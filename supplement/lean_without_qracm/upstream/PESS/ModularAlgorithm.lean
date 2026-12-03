module

public import PESS.ModularProductSolver

@[expose] public section

open scoped BigOperators

namespace PESS.ModularAlgorithm

open PESS.CarryCore PESS.KernelDomain PESS.KernelStructure PESS.StabilityProfile
open PESS.CoreProductEncoding PESS.DenseBin PESS.DenseAlgorithmLaw PESS.AlgorithmComposition

variable {m q : ℕ} [NeZero q]

def key (d : Fin m → ℕ) (a : Fin m → ℤ) (x : DigitBox d) : ZMod q := weightedSum a x.val

/-- Raw-input modular solver: the product representation is built internally. -/
noncomputable def solverLaw (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  PESS.ModularProductSolver.solverLaw (q := q) (fullDescription d a hd) S hS

theorem solverLaw_correct (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (S : ℕ) (hS : 1 ≤ S) (hq : q < boxPopulation d) :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ key (q := q) d a xy.1 = key (q := q) d a xy.2) →
      (solverLaw (q := q) d a hd S hS).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (solverLaw (q := q) d a hd S hS) := by
  refine ⟨PESS.ModularProductSolver.solverLaw_support (q := q) (fullDescription d a hd) S hS, ?_⟩
  exact PESS.ModularProductSolver.solverLaw_success (q := q) (fullDescription d a hd) S hS
    (by simpa only [digitBox_card] using hq)

/-- The actual prefix truncation retains just enough numerical digits to
cross the modulus; its population is between q+1 and 2q. -/
structure Restriction (d : Fin m → ℕ) (q : ℕ) where
  index : Fin m
  size : ℕ
  positive : 1 ≤ size
  withinDigit : size ≤ d index
  lower : q < place d index * size
  upper : place d index * size ≤ 2 * q

def restriction (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) : Restriction d q := by
  have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
  cases m with
  | zero =>
      have hN : boxPopulation d = 1 := by simp [boxPopulation]
      omega
  | succ n =>
      let i := firstCrossing d (q + 1) (by omega)
      let t := crossingDigits (q + 1) (place d i)
      have hp : 0 < place d i := place_positive d hd i
      have hb : place d i < q + 1 := firstCrossing_before d (q + 1) (by omega) (by omega)
      have hr : q + 1 ≤ place d i * d i := firstCrossing_reaches d (q + 1) (by omega)
      obtain ⟨ht, htd, hlo, hhi⟩ := crossingDigits_bounds (q + 1) (place d i) (d i) hp hb hr
      change 2 ≤ t at ht
      change t ≤ d i at htd
      change q + 1 ≤ place d i * t at hlo
      change place d i * t < q + 1 + place d i at hhi
      exact ⟨i, t, by omega, htd, by omega, by omega⟩

def includeRestriction (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) :
    LowDigits d (restriction d hd hq).index (restriction d hd hq).size → DigitBox d :=
  includeLow d (restriction d hd hq).index (restriction d hd hq).size hd (restriction d hd hq).withinDigit

theorem restriction_population (d : Fin m → ℕ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) :
    q < Fintype.card (LowDigits d (restriction d hd hq).index (restriction d hd hq).size) ∧
    Fintype.card (LowDigits d (restriction d hd hq).index (restriction d hd hq).size) ≤ 2 * q := by
  rw [lowDigits_card]
  exact ⟨(restriction d hd hq).lower, (restriction d hd hq).upper⟩

noncomputable def restrictedLaw (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) (S : ℕ) (hS : 1 ≤ S) : Law (Option (DigitBox d × DigitBox d)) :=
  let r := restriction d hd hq
  push (PESS.ModularProductSolver.solverLaw (q := q)
    (lowDescription d a hd r.index r.size r.positive) S hS)
    (fun xy => (includeRestriction d hd hq xy.1, includeRestriction d hd hq xy.2))

theorem restrictedLaw_support (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) (S : ℕ) (hS : 1 ≤ S) (xy : DigitBox d × DigitBox d)
    (hbad : ¬(xy.1 ≠ xy.2 ∧ key (q := q) d a xy.1 = key (q := q) d a xy.2)) :
    (restrictedLaw d a hd hq S hS).weight (some xy) = 0 := by
  apply push_support _ _
    (fun z => z.1 ≠ z.2 ∧ (weightedSum a z.1.val : ZMod q) = (weightedSum a z.2.val : ZMod q))
    (fun z => z.1 ≠ z.2 ∧ key (q := q) d a z.1 = key (q := q) d a z.2)
    (PESS.ModularProductSolver.solverLaw_support (q := q)
      (lowDescription d a hd (restriction d hd hq).index (restriction d hd hq).size
        (restriction d hd hq).positive) S hS)
  · intro z hz
    refine ⟨?_, hz.2⟩
    intro he
    exact hz.1 (includeLow_injective d (restriction d hd hq).index (restriction d hd hq).size
      hd (restriction d hd hq).withinDigit he)
  · exact hbad

/-- Modulus-sized reduction and complete quantum-law correctness compose
for arbitrary signed, binary-encoded weighted digit boxes. -/
theorem restrictedLaw_correct (d : Fin m → ℕ) (a : Fin m → ℤ) (hd : ∀h, 1 ≤ d h)
    (hq : q < boxPopulation d) (S : ℕ) (hS : 1 ≤ S) :
    (∀xy, ¬(xy.1 ≠ xy.2 ∧ key (q := q) d a xy.1 = key (q := q) d a xy.2) →
      (restrictedLaw d a hd hq S hS).weight (some xy) = 0) ∧
    (2 : ℝ) / 3 ≤ success (restrictedLaw d a hd hq S hS) := by
  refine ⟨restrictedLaw_support d a hd hq S hS, ?_⟩
  rw [restrictedLaw, push_success]
  exact PESS.ModularProductSolver.solverLaw_success _ _ _ (restriction_population d hd hq).1

end PESS.ModularAlgorithm
