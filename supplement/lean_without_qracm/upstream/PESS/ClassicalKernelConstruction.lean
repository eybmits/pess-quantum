module

public import PESS.ClassicalStructuralArithmetic

@[expose] public section

/-!
# Counted modular-kernel constructor

The branch predicates and stored modulus are produced by counted integer
arithmetic. The returned typed recovery closure is the one in the original
kernel constructor; its application is counted separately.
-/

namespace PESS.ClassicalKernelConstruction

open ClassicalCoordinates ClassicalRecovery ClassicalStructuralArithmetic
open CarryCore KernelStructure KernelDomain KernelLifting KernelConstruction
open StabilityFourier StabilityProfile

set_option maxHeartbeats 2400000

variable {m : ℕ}

def fullRun (d a : Fin m → ℕ) : Run (Data d a) :=
  let W := ClassicalOrdering.span d a
  ⟨⟨.full, (W.value : ℤ) + 1, fun x y => (x, y)⟩, W.trace ++ [.add, .write]⟩

theorem fullRun_value (d a : Fin m → ℕ) : (fullRun d a).value = fullData d a := by
  simp only [fullRun, ClassicalOrdering.span_value, fullData]

theorem fullRun_cost (d a : Fin m → ℕ) : (fullRun d a).cost = 8 * m + 2 := by
  have hw := ClassicalOrdering.span_cost d a
  simp only [fullRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def noWrapRun (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀j, 1 ≤ d j) (htd : t ≤ d i) : Run (Data d a) :=
  let W := truncatedSpanRun d a i t
  ⟨⟨.low i t, W.value + 1,
    fun x y => (includeLow d i t hd htd x, includeLow d i t hd htd y)⟩,
    W.trace ++ [.add, .write]⟩

theorem noWrapRun_value (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀j, 1 ≤ d j) (htd : t ≤ d i) :
    (noWrapRun d a i t hd htd).value = noWrapData d a i t hd htd := by
  simp only [noWrapRun, truncatedSpanRun_value, noWrapData]

theorem noWrapRun_cost (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (hd : ∀j, 1 ≤ d j) (htd : t ≤ d i) :
    (noWrapRun d a i t hd htd).cost = 8 * i.val + 8 := by
  have hw := truncatedSpanRun_cost d a i t
  simp only [noWrapRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def prefixRun (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀j, 2 ≤ d j) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ)) : Run (Data d a) :=
  ⟨prefixData d a i hd ha hspan, [.read, .write]⟩

theorem prefixRun_value (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀j, 2 ≤ d j) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ)) :
    (prefixRun d a i hd ha hspan).value = prefixData d a i hd ha hspan := rfl

theorem prefixRun_cost (d a : Fin m → ℕ) (i : Fin m)
    (hd : ∀j, 2 ≤ d j) (ha : 0 < a i)
    (hspan : prefixSpan d a i < (d i : ℤ) * (a i : ℤ)) :
    (prefixRun d a i hd ha hspan).cost = 2 := rfl

def carryRun (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (htd : t ≤ d i) : Run (Data d a) :=
  let c := selector (fun k => (a k : ℤ)) d i j t
  ⟨⟨.low i t, c.value, fun x y => liftKernelPair (fun k => (a k : ℤ)) d i j t hd hij htd x y⟩,
    c.trace ++ [.write]⟩

theorem carryRun_value (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (htd : t ≤ d i)
    (hc : 0 < selectorWeight (fun k => (a k : ℤ)) d i j t)
    (hspan : truncatedSpan d a i t < 2 * selectorWeight (fun k => (a k : ℤ)) d i j t) :
    (carryRun d a i j t hd hij htd).value = carryData d a i j t hd hij htd hc hspan := by
  simp only [carryRun, selector_value, carryData]

theorem carryRun_cost (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hd : ∀k, 2 ≤ d k) (hij : i < j) (htd : t ≤ d i) :
    (carryRun d a i j t hd hij htd).cost = 17 * m + 4 := by
  have hc := selector_cost (fun k => (a k : ℤ)) d i j t
  simp only [carryRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def construct (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) : Run (Data d a) := by
  have hd1 : ∀i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hA : 1 ≤ A d a := by
    have h := StabilityOrdering.deviation_span_gap d a hd1
    have hneg : (boxSpan d a : ℤ) + 1 - (boxPopulation d : ℤ) < 0 := by omega
    rw [abs_of_neg hneg] at h
    change 1 ≤ StabilityOrdering.deviation d a
    omega
  let dev := deviation d a
  let N := ClassicalStructuralArithmetic.population d
  let E := dev.value.toNat
  have hEcast : (E : ℤ) = A d a := by
    dsimp only [E, dev]
    rw [deviation_value]
    exact Int.toNat_of_nonneg (by omega)
  have hEpos : 1 ≤ E := by omega
  by_cases hsmall : N.value < 8 * E
  · let result := fullRun d a
    exact ⟨result.value, dev.trace ++ N.trace ++ [.multiply, .compare] ++ result.trace⟩
  · cases m with
    | zero =>
      have hfalse : ¬boxSpan d a + 1 < boxPopulation d := by simp [boxSpan, boxPopulation]
      exact False.elim (hfalse hpess)
    | succ n =>
      have hN : 8 * E ≤ boxPopulation d := by
        rw [← population_value d]
        change 8 * E ≤ N.value
        omega
      let found := firstCrossingRun d (8 * E)
      let i := found.value
      have hi : i = firstCrossing d (8 * E) hN := firstCrossingRun_value d (8 * E) hN
      have hbefore : place d i < 8 * E := by rw [hi]; exact firstCrossing_before d (8 * E) hN (by omega)
      have hreach : 8 * E ≤ place d i * d i := by rw [hi]; exact firstCrossing_reaches d (8 * E) hN
      have hP : 0 < place d i := place_positive d hd1 i
      have hreachZ : 8 * A d a ≤ (place d i : ℤ) * (d i : ℤ) := by
        have h : 8 * (E : ℤ) ≤ (place d i : ℤ) * (d i : ℤ) := by exact_mod_cast hreach
        rwa [hEcast] at h
      let delta := etaRun d a i
      by_cases hneg : delta.value < 0
      · have hneg' : eta d a i < 0 := by simpa only [delta, etaRun_value] using hneg
        have hmod : a i < place d i := by unfold eta at hneg'; omega
        have hW : prefixSpan d a i ≤ (place d i : ℤ) - 1 + A d a := by
          have h := (abs_le.mp (prefixSlack_bound d a hd1 i)).2
          unfold prefixSlack at h
          omega
        have hdev : ((d i : ℤ) - 1) * ((place d i : ℤ) - (a i : ℤ)) ≤ A d a := by
          have h := coordinate_deviation_bound d a i
          rw [abs_of_neg hneg'] at h
          have hcap : ((d i - 1 : ℕ) : ℤ) = (d i : ℤ) - 1 := by have := hd i; omega
          rw [hcap] at h
          simpa only [eta, neg_sub] using h
        have hspan := negative_branch_arithmetic (place d i : ℤ) (d i : ℤ) (a i : ℤ)
          (prefixSpan d a i) (A d a)
          (by exact_mod_cast (show 1 ≤ place d i by omega))
          (by exact_mod_cast hd i) hA hreachZ (by exact_mod_cast hmod) hdev hW
        let result := prefixRun d a i hd (ha i) hspan
        exact ⟨result.value, dev.trace ++ N.trace ++ [.multiply, .compare] ++ found.trace ++
          delta.trace ++ [.compare] ++ result.trace⟩
      · have hdelta : 0 ≤ eta d a i := by
          have hne : ¬eta d a i < 0 := by simpa only [delta, etaRun_value] using hneg
          omega
        let P := prefixProduct d i
        let cut := ceilDivide (8 * E) P.value
        let t := cut.value
        have ht : t = crossingDigits (8 * E) (place d i) := by
          simp only [t, cut, ceilDivide_value, P, prefix_value, crossingDigits]
        obtain ⟨ht2, htd, hLlo, hLhi⟩ := crossingDigits_bounds (8 * E) (place d i) (d i) hP hbefore hreach
        rw [← ht] at ht2 htd hLlo hLhi
        have ht1 : 1 ≤ t := by omega
        let slack := truncatedSlackRun d a i t
        by_cases hu : slack.value < 0
        · let result := noWrapRun d a i t hd1 htd
          exact ⟨result.value, dev.trace ++ N.trace ++ [.multiply, .compare] ++ found.trace ++
            delta.trace ++ [.compare] ++ P.trace ++ cut.trace ++ slack.trace ++ [.compare] ++ result.trace⟩
        · have he : 0 ≤ truncatedSlack d a i t := by
            have hne : ¬truncatedSlack d a i t < 0 := by simpa only [slack, truncatedSlackRun_value] using hu
            omega
          have hle : truncatedSlack d a i t ≤ completedSlack d a i :=
            completedSlack_ge_truncated d a i t ht1 htd hdelta
          have hne := slackCrossSet_nonempty d a hd1 i (truncatedSlack d a i t) hpess he hle
          let next := firstSlackRun d a i slack.value
          let j := next.value
          have hj : j = firstSlackCrossing d a i (truncatedSlack d a i t) hne := by
            simp only [j, next, slack, truncatedSlackRun_value, firstSlackRun_value d a i _ hne]
          have hscale : 8 * A d a ≤ ((place d i * t : ℕ) : ℤ) := by
            have h : 8 * (E : ℤ) ≤ ((place d i * t : ℕ) : ℤ) := by exact_mod_cast hLlo
            rwa [hEcast] at h
          obtain ⟨hij, hc, hmod, hspan⟩ := selected_selector_bounds d a hd i t ht1 htd hA hscale hle hne
          rw [← hj] at hij hc hmod hspan
          let result := carryRun d a i j t hd hij htd
          exact ⟨result.value, dev.trace ++ N.trace ++ [.multiply, .compare] ++ found.trace ++
            delta.trace ++ [.compare] ++ P.trace ++ cut.trace ++ slack.trace ++ [.compare] ++ next.trace ++ result.trace⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem construct_value (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    (construct d a hd ha hpess).value = (KernelConstruction.construct d a hd ha hpess).val := by
  cases m with
  | zero =>
    have hn : ¬boxSpan d a + 1 < boxPopulation d := by simp [boxSpan, boxPopulation]
    exact False.elim (hn hpess)
  | succ n =>
    unfold construct KernelConstruction.construct
    simp only [deviation_value, population_value, Nat.casesAuxOn, id]
    by_cases hs : boxPopulation d < 8 * (A d a).toNat
    · simp only [dite_eq_left hs, fullRun_value]
    · have hN : 8 * (A d a).toNat ≤ boxPopulation d := by omega
      simp only [dite_eq_right hs, firstCrossingRun_value d (8 * (A d a).toNat) hN,
        etaRun_value, id]
      let i := firstCrossing d (8 * (A d a).toNat) hN
      by_cases hneg : eta d a i < 0
      · simp only [show eta d a (firstCrossing d (8 * (A d a).toNat) hN) < 0 from hneg,
          dite_true, prefixRun_value]
      · simp only [show ¬eta d a (firstCrossing d (8 * (A d a).toNat) hN) < 0 from hneg,
          dite_false, prefix_value, ceilDivide_value, truncatedSlackRun_value, id, crossingDigits]
        let t := crossingDigits (8 * (A d a).toNat) (place d i)
        by_cases hu : truncatedSlack d a i t < 0
        · simp only [show truncatedSlack d a (firstCrossing d (8 * (A d a).toNat) hN)
              (8 * (A d a).toNat ⌈/⌉ place d (firstCrossing d (8 * (A d a).toNat) hN)) < 0 from hu,
            dite_true, noWrapRun_value]
        · have hd1 : ∀j, 1 ≤ d j := fun j => le_trans (by decide) (hd j)
          have hA : 1 ≤ A d a := by
            have h := StabilityOrdering.deviation_span_gap d a hd1
            have hh : (boxSpan d a : ℤ) + 1 - (boxPopulation d : ℤ) < 0 := by omega
            rw [abs_of_neg hh] at h
            change 1 ≤ StabilityOrdering.deviation d a
            omega
          have hE : 1 ≤ (A d a).toNat := by omega
          have hbefore := firstCrossing_before d (8 * (A d a).toNat) hN (by omega)
          have hreach := firstCrossing_reaches d (8 * (A d a).toNat) hN
          have hb := crossingDigits_bounds (8 * (A d a).toNat) (place d i) (d i)
            (place_positive d hd1 i) hbefore hreach
          change 2 ≤ t ∧ t ≤ d i ∧ _ at hb
          have hle := completedSlack_ge_truncated d a i t (by omega) hb.2.1 (by omega)
          have hne := slackCrossSet_nonempty d a hd1 i (truncatedSlack d a i t) hpess (by omega) hle
          have hnext := firstSlackRun_value d a i (truncatedSlack d a i t) hne
          dsimp only [i, t, crossingDigits] at hnext
          simp only [show ¬truncatedSlack d a (firstCrossing d (8 * (A d a).toNat) hN)
              (8 * (A d a).toNat ⌈/⌉ place d (firstCrossing d (8 * (A d a).toNat) hN)) < 0 from hu,
            dite_false, hnext,
            carryRun, selector_value, carryData, id]

theorem construct_cost (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    (construct d a hd ha hpess).cost ≤ 500 * (m + 1) ^ 2 := by
  cases m with
  | zero =>
    have hn : ¬boxSpan d a + 1 < boxPopulation d := by simp [boxSpan, boxPopulation]
    exact False.elim (hn hpess)
  | succ n =>
    let E := (deviation d a).value.toNat
    let i := (firstCrossingRun d (8 * E)).value
    let t := (ceilDivide (8 * E) (prefixProduct d i).value).value
    let j := (firstSlackRun d a i (truncatedSlackRun d a i t).value).value
    have hi := i.isLt
    have hdev := deviation_cost d a
    have hpop := population_cost d
    have hfull := ClassicalOrdering.span_cost d a
    have hfound := firstCrossingRun_cost d (8 * E)
    have hdelta := etaRun_cost d a i
    have hP := prefix_cost d i
    have hcut := ceilDivide_cost (8 * E) (prefixProduct d i).value
    have hslack := truncatedSlackRun_cost d a i t
    have hspan := truncatedSpanRun_cost d a i t
    have hnext := firstSlackRun_cost d a i (truncatedSlackRun d a i t).value
    have hselector := selector_cost (fun k => (a k : ℤ)) d i j t
    unfold construct
    dsimp only [Nat.casesAuxOn, id]
    split_ifs
    all_goals simp only [fullRun, noWrapRun, prefixRun, carryRun, Run.cost,
      List.length_append, List.length_cons, List.length_nil, id, E, i, t, j] at *
    all_goals nlinarith

theorem construct_input_cost (d a : Fin m → ℕ) (hd : ∀i, 2 ≤ d i) (ha : ∀i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    (construct d a hd ha hpess).cost ≤ 500 * (MainResourceBounds.inputBits d a + 1) ^ 2 := by
  have hm : m ≤ MainResourceBounds.inputBits d a := by unfold MainResourceBounds.inputBits; omega
  exact (construct_cost d a hd ha hpess).trans (by gcongr)

end PESS.ClassicalKernelConstruction
