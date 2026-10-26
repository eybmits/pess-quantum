module

public import PESS.ClassicalStructuralArithmetic

@[expose] public section

/-!
# Counted uniform core-family constructor

The returned core plan is computed from the deviation, population,
completed-prefix scan, ceiling quotient, digit quotient/remainder, and
macro-block product.  Its value is the original certified constructor's
plan; proofs attached to the plan do not contribute runtime operations.
-/

namespace PESS.ClassicalCoreConstruction

open ClassicalCoordinates ClassicalStructuralArithmetic KernelStructure
open StabilityFourier StabilityProfile CorePartition CoreFamilyUniform

set_option maxHeartbeats 1800000

def construct {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (hA : 1 ≤ A d a) :
    Run (Plan d) := by
  let dev := deviation d a
  let N := population d
  let E := dev.value.toNat
  have hEcast : (E : ℤ) = A d a := by
    dsimp only [E, dev]
    rw [deviation_value]
    exact Int.toNat_of_nonneg (by omega)
  have hE : 1 ≤ E := by omega
  by_cases hs : N.value < 8 * E
  · exact ⟨.full, dev.trace ++ N.trace ++ [.multiply, .compare, .write]⟩
  · cases m with
    | zero =>
      have hN : N.value = 1 := by simp [N, population_value, boxPopulation]
      omega
    | succ n =>
      have hN : 8 * E ≤ boxPopulation d := by rw [← population_value d]; change 8 * E ≤ N.value; omega
      let found := firstCrossingRun d (8 * E)
      let i := found.value
      have hi : i = firstCrossing d (8 * E) hN := firstCrossingRun_value d (8 * E) hN
      let P := prefixProduct d i
      let cut := ceilDivide (8 * E) P.value
      let t := cut.value
      have ht : t = crossingDigits (8 * E) (place d i) := by
        simp only [t, cut, ceilDivide_value, P, prefix_value, crossingDigits]
      have hP : 0 < place d i := place_positive d (fun j => le_trans (by decide) (hd j)) i
      have hbefore := firstCrossing_before d (8 * E) hN (by omega)
      have hreach := firstCrossing_reaches d (8 * E) hN
      rw [← hi] at hbefore hreach
      change 8 * E ≤ place d i * d i at hreach
      obtain ⟨ht2, htd, _, _⟩ := crossingDigits_bounds (8 * E) (place d i) (d i) hP hbefore hreach
      rw [← ht] at ht2 htd
      let b := scale d i t (by omega) htd
      let blocks := blockCountRun d i b.k
      exact ⟨if blocks.value = 1 then .full else .split i b,
        dev.trace ++ N.trace ++ [.multiply, .compare] ++ found.trace ++ P.trace ++ cut.trace ++
          [.read, .divide, .remainder, .write, .write] ++ blocks.trace ++ [.compare, .write]⟩

private def planCode {m : ℕ} {d : Fin m → ℕ} : Plan d → Option (Fin m × ℕ × ℕ × ℕ)
  | .full => none
  | .split i b => some (i, b.t, b.k, b.r)

private theorem planCode_injective {m : ℕ} {d : Fin m → ℕ} : Function.Injective (planCode (d := d)) := by
  intro p q hpq
  cases p with
  | full =>
      cases q with
      | full => rfl
      | split j c => simp [planCode] at hpq
  | split i b =>
      cases q with
      | full => simp [planCode] at hpq
      | split j c =>
          simp only [planCode, Option.some.injEq, Prod.mk.injEq] at hpq
          rcases hpq with ⟨hij, ht, hk, hr⟩
          subst j
          have hbc : b = c := by
            cases b
            cases c
            simp_all only [Scale.mk.injEq]
          cases hbc
          rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem construct_value {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (hA : 1 ≤ A d a) :
    (construct d a hd hA).value = (CoreFamilyUniform.construct d a hd hA).val := by
  cases m with
  | zero =>
    have hz : A d a = 0 := by rfl
    omega
  | succ n =>
    apply planCode_injective
    unfold construct CoreFamilyUniform.construct
    simp only [deviation_value, population_value, Nat.casesAuxOn, id]
    by_cases hs : boxPopulation d < 8 * (A d a).toNat
    · simp only [dite_eq_left hs]
    · have hN : 8 * (A d a).toNat ≤ boxPopulation d := by omega
      simp only [dite_eq_right hs]
      simp only [firstCrossingRun_value d (8 * (A d a).toNat) hN, prefix_value,
        ceilDivide_value, blockCountRun_value, id, scale, crossingDigits,
        deviation_value]
      simp only [blockCountRun, population_value, collect, blockCount, macroRadix]
      split_ifs <;> simp_all only [planCode, macroRadix, deviation_value,
        firstCrossingRun_value d (8 * (A d a).toNat) hN]
      all_goals
        rename_i hk1 hk2
        first | exact False.elim (hk1 hk2) | exact False.elim (hk2 hk1)

theorem construct_cost {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (hA : 1 ≤ A d a) :
    (construct d a hd hA).cost ≤ 100 * (m + 1) ^ 2 := by
  cases m with
  | zero =>
    have hz : A d a = 0 := by rfl
    omega
  | succ n =>
    have hdev := deviation_cost d a
    have hpop := population_cost d
    let E := (deviation d a).value.toNat
    have hfound := firstCrossingRun_cost d (8 * E)
    let i := (firstCrossingRun d (8 * E)).value
    have hi := i.isLt
    have hP := prefix_cost d i
    have hcut := ceilDivide_cost (8 * E) (prefixProduct d i).value
    have hblocks := blockCountRun_cost d i (d i / (ceilDivide (8 * E) (prefixProduct d i).value).value)
    unfold construct
    dsimp only [Nat.casesAuxOn, id, scale]
    split_ifs with hs hk
    all_goals simp only [Run.cost, List.length_append, List.length_cons, List.length_nil,
      id, scale, E, i] at *
    all_goals first | nlinarith | skip

theorem construct_input_cost {m : ℕ} (d a : Fin m → ℕ) (hd : ∀j, 2 ≤ d j) (hA : 1 ≤ A d a) :
    (construct d a hd hA).cost ≤ 100 * (MainResourceBounds.inputBits d a + 1) ^ 2 := by
  have hm : m ≤ MainResourceBounds.inputBits d a := by unfold MainResourceBounds.inputBits; omega
  exact (construct_cost d a hd hA).trans (by gcongr)

end PESS.ClassicalCoreConstruction
