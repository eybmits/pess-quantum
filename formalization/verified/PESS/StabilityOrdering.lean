module

public import PESS.StabilityProfile
public import PESS.MixedRadix
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The constructive stability ordering

The coordinate selector scans explicit integer scores. The recursive program
uses only the visible weights, capacities, and outside span. It never uses
the representation profile or its defect to choose a branch.
-/

open scoped BigOperators

namespace PESS.StabilityOrdering

open PESS.StabilityFourier PESS.StabilityProfile

/-- Deterministic minimum-score scan, breaking ties in favor of the earlier
coordinate. Every comparison is on an explicitly supplied integer. -/
def minimumIndex : (n : ℕ) → (Fin (n + 1) → ℤ) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, f =>
      let j := minimumIndex n (fun i => f i.castSucc)
      if f (Fin.last (n + 1)) < f j.castSucc then Fin.last (n + 1) else j.castSucc

theorem minimumIndex_le (n : ℕ) (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    f (minimumIndex n f) ≤ f i := by
  induction n with
  | zero => have hi : i = 0 := Fin.ext (by omega); subst i; exact le_rfl
  | succ n ih =>
      dsimp only [minimumIndex]
      split_ifs with h
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · exact le_rfl
        · exact le_trans (le_of_lt h) (ih (fun i => f i.castSucc) k)
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · exact le_of_not_gt h
        · exact ih (fun i => f i.castSucc) k

def selectCoordinate {n : ℕ} (d a : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  minimumIndex n (fun i => |((d i * a i : ℕ) : ℤ) - ((boxSpan d a : ℤ) + 1)|)

theorem selected_period_close {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i)
    (hLD : 8 * boxDefect d a ≤ boxSpan d a + 1) :
    |((d (selectCoordinate d a) * a (selectCoordinate d a) : ℕ) : ℤ) -
      ((boxSpan d a : ℤ) + 1)| ≤ 2 * (boxDefect d a : ℤ) := by
  by_cases hz : boxDefect d a = 0
  · obtain ⟨j, hj⟩ := exists_exact_period d a hd ha hz
    have hmin := minimumIndex_le n
      (fun i => |((d i * a i : ℕ) : ℤ) - ((boxSpan d a : ℤ) + 1)|) j
    change |((d (selectCoordinate d a) * a (selectCoordinate d a) : ℕ) : ℤ) -
      ((boxSpan d a : ℤ) + 1)| ≤ _ at hmin
    simpa [hj, hz] using hmin
  · obtain ⟨j, hj⟩ := exists_near_period d a hd ha (by omega) hLD
    have hjZ : |((d j * a j : ℕ) : ℤ) - ((boxSpan d a : ℤ) + 1)| ≤
        2 * (boxDefect d a : ℤ) := by
      exact_mod_cast le_of_lt hj
    have hm := minimumIndex_le n
      (fun i => |((d i * a i : ℕ) : ℤ) - ((boxSpan d a : ℤ) + 1)|) j
    exact le_trans hm hjZ

/-- A permutation whose last coordinate is the selected digit and whose
preceding coordinates follow the outside permutation. -/
def appendPermutation {n : ℕ} (j : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr p).trans (finSuccEquiv' j).symm)

@[simp] theorem appendPermutation_last {n : ℕ} (j : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    appendPermutation j p (Fin.last n) = j := by
  simp [appendPermutation]

@[simp] theorem appendPermutation_castSucc {n : ℕ} (j : Fin (n + 1))
    (p : Equiv.Perm (Fin n)) (i : Fin n) :
    appendPermutation j p i.castSucc = j.succAbove (p i) := by
  simp [appendPermutation, finSuccEquiv'_last_apply_castSucc]

/-- Exact weighted deviation, evaluated recursively in mixed-radix order. -/
def deviation : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → ℤ
  | 0, _, _ => 0
  | n + 1, d, a =>
      deviation (fun i : Fin n => d i.castSucc) (fun i : Fin n => a i.castSucc) +
      ((d (Fin.last n) - 1 : ℕ) : ℤ) *
        |(a (Fin.last n) : ℤ) - (boxPopulation (fun i : Fin n => d i.castSucc) : ℤ)|

theorem deviation_nonneg {n : ℕ} (d a : Fin n → ℕ) : 0 ≤ deviation d a := by
  induction n with
  | zero => simp [deviation]
  | succ n ih =>
      unfold deviation
      exact add_nonneg (ih _ _) (mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _))

theorem population_positive {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    0 < boxPopulation d := by
  exact Finset.prod_pos (fun i hi => hd i)

theorem deviation_trivial_bound {n : ℕ} (d a : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    deviation d a ≤ (boxSpan d a : ℤ) + (boxPopulation d : ℤ) - 1 := by
  induction n with
  | zero => simp [deviation, boxSpan, boxPopulation]
  | succ n ih =>
      have hp := ih (fun i : Fin n => d i.castSucc) (fun i : Fin n => a i.castSucc)
        (fun i => hd i.castSucc)
      have ha : |(a (Fin.last n) : ℤ) - (boxPopulation (fun i : Fin n => d i.castSucc) : ℤ)| ≤
          (a (Fin.last n) : ℤ) + (boxPopulation (fun i : Fin n => d i.castSucc) : ℤ) := by
        apply abs_le.mpr
        constructor <;> omega
      have hmul := mul_le_mul_of_nonneg_left ha
        (Int.natCast_nonneg (d (Fin.last n) - 1))
      have hspan := span_split d a (Fin.last n)
      have hpop := population_split d (Fin.last n)
      have hlast : ((d (Fin.last n) - 1 : ℕ) : ℤ) = (d (Fin.last n) : ℤ) - 1 := by
        have := hd (Fin.last n)
        omega
      have houtd : outside d (Fin.last n) = (fun i : Fin n => d i.castSucc) := by
        funext i
        simp [outside]
      have houta : outside a (Fin.last n) = (fun i : Fin n => a i.castSucc) := by
        funext i
        simp [outside]
      rw [houtd, houta] at hspan
      rw [houtd] at hpop
      unfold deviation
      rw [hspan, hpop]
      push_cast
      rw [hlast] at hmul ⊢
      nlinarith

theorem deviation_appendPermutation {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    deviation (fun i => d (appendPermutation j p i)) (fun i => a (appendPermutation j p i)) =
      deviation (fun i => outside d j (p i)) (fun i => outside a j (p i)) +
      ((d j - 1 : ℕ) : ℤ) * |(a j : ℤ) - (boxPopulation (outside d j) : ℤ)| := by
  rw [deviation]
  simp only [appendPermutation_castSucc, appendPermutation_last]
  have hprod : boxPopulation (fun i => d (j.succAbove (p i))) =
      boxPopulation (outside d j) := by
    exact Equiv.prod_comp p (outside d j)
  rw [hprod]

/-- The paper's actual branch rule: recurse exactly when the outside span is
less than twice the selected weight; otherwise retain outside order. -/
def ordering : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | 0, _, _ => Equiv.refl _
  | _n + 1, d, a =>
      let j := selectCoordinate d a
      let p := if boxSpan (outside d j) (outside a j) < 2 * a j then
          ordering (outside d j) (outside a j)
        else Equiv.refl _
      appendPermutation j p

theorem span_permutation {n : ℕ} (d a : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    boxSpan (fun i => d (p i)) (fun i => a (p i)) = boxSpan d a := by
  exact Equiv.sum_comp p (fun i => (d i - 1) * a i)

theorem population_permutation {n : ℕ} (d : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    boxPopulation (fun i => d (p i)) = boxPopulation d := by
  exact Equiv.prod_comp p d

theorem deviation_permutation_trivial {n : ℕ} (d a : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i) (p : Equiv.Perm (Fin n)) :
    deviation (fun i => d (p i)) (fun i => a (p i)) ≤
      (boxSpan d a : ℤ) + (boxPopulation d : ℤ) - 1 := by
  have h := deviation_trivial_bound (fun i => d (p i)) (fun i => a (p i)) (fun i => hd (p i))
  simpa only [span_permutation, population_permutation] using h

/-- Integer arithmetic for the nonpeelable case. The deliberately loose
`17D` conclusion matches the manuscript; no fractional constants are needed. -/
theorem nonpeelable_cost_bound (d a P V D : ℤ)
    (hd : 2 ≤ d) (ha : 1 ≤ a) (_hP : 1 ≤ P) (hV : 2 * a ≤ V) (_hD : 0 ≤ D)
    (hnear : |d * a - (V + (d - 1) * a + 1)| ≤ 2 * D)
    (hmass : |d * P - (V + (d - 1) * a + 1)| ≤ D) :
    V + P - 1 + (d - 1) * |a - P| ≤ 17 * D := by
  have hnlo := (abs_le.mp hnear).1
  have hnhi := (abs_le.mp hnear).2
  have hlo := (abs_le.mp hmass).1
  have hhi := (abs_le.mp hmass).2
  have haD : a ≤ 2 * D := by nlinarith
  have hVD : V ≤ 4 * D := by nlinarith
  have hdiff : |d * a - d * P| ≤ 3 * D := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hfactor : |d * a - d * P| = d * |a - P| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  rw [hfactor] at hdiff
  have habs : 0 ≤ |a - P| := abs_nonneg _
  have hcharge : (d - 1) * |a - P| ≤ 3 * D := by nlinarith
  have hPD : P ≤ 5 * D := by
    by_cases hPa : P ≤ a
    · linarith
    · have hlt : a < P := by omega
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdiff
      have hm := mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ P - a by omega)
      nlinarith
  linarith

/-- The actual deterministic recursive ordering satisfies the complete
stability estimate. Its choices use no defect or collision-count oracle. -/
theorem ordering_stability {n : ℕ} (d a : Fin n → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i) :
    deviation (fun i => d (ordering d a i)) (fun i => a (ordering d a i)) ≤
      17 * (boxDefect d a : ℤ) := by
  induction n with
  | zero =>
      change 0 ≤ 17 * (boxDefect d a : ℤ)
      positivity
  | succ n ih =>
      by_cases hsmall : boxSpan d a + 1 < 8 * boxDefect d a
      · have htriv := deviation_permutation_trivial d a
          (fun i => by have := hd i; omega) (ordering d a)
        have hmass := population_span_gap d a
        have hhi := (abs_le.mp hmass).2
        omega
      · have hLD : 8 * boxDefect d a ≤ boxSpan d a + 1 := by omega
        let j := selectCoordinate d a
        have hdj : 0 < d j := by have := hd j; omega
        by_cases hpeel : boxSpan (outside d j) (outside a j) < 2 * a j
        · have hrec := ih (outside d j) (outside a j) (fun i => hd (j.succAbove i))
            (fun i => ha (j.succAbove i))
          have hcharge := actual_peeling_charge d a j hdj (ha j) hpeel
          have hnonneg : 0 ≤ ((d j - 1 : ℕ) : ℤ) *
              |(a j : ℤ) - (boxPopulation (outside d j) : ℤ)| := by positivity
          change deviation (fun i => d (appendPermutation j
            (if boxSpan (outside d j) (outside a j) < 2 * a j then
              ordering (outside d j) (outside a j) else Equiv.refl _) i))
            (fun i => a (appendPermutation j
            (if boxSpan (outside d j) (outside a j) < 2 * a j then
              ordering (outside d j) (outside a j) else Equiv.refl _) i)) ≤ _
          rw [ite_eq_left hpeel, deviation_appendPermutation]
          linarith
        · have hnear := selected_period_close d a hd ha hLD
          change |((d j * a j : ℕ) : ℤ) - ((boxSpan d a : ℤ) + 1)| ≤
            2 * (boxDefect d a : ℤ) at hnear
          have hmass := population_span_gap d a
          have hcost := deviation_trivial_bound (outside d j) (outside a j)
            (fun i => le_trans (by decide : 1 ≤ 2) (hd (j.succAbove i)))
          have hP := population_positive (outside d j)
            (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hd (j.succAbove i)))
          have hspan := span_split d a j
          have hpop := population_split d j
          have hcap : ((d j - 1 : ℕ) : ℤ) = (d j : ℤ) - 1 := by omega
          rw [hspan, hpop] at hmass
          rw [hspan] at hnear
          push_cast at hmass hnear
          rw [hcap] at hmass hnear
          have hbound := nonpeelable_cost_bound (d j : ℤ) (a j : ℤ)
            (boxPopulation (outside d j) : ℤ) (boxSpan (outside d j) (outside a j) : ℤ)
            (boxDefect d a : ℤ) (by exact_mod_cast hd j) (by exact_mod_cast ha j)
            (by exact_mod_cast hP) (by exact_mod_cast (show 2 * a j ≤ boxSpan (outside d j) (outside a j) by omega))
            (Int.natCast_nonneg _) (by simpa [add_comm, add_left_comm, add_assoc] using hnear)
            (by simpa [add_comm, add_left_comm, add_assoc] using hmass)
          change deviation (fun i => d (appendPermutation j
            (if boxSpan (outside d j) (outside a j) < 2 * a j then
              ordering (outside d j) (outside a j) else Equiv.refl _) i))
            (fun i => a (appendPermutation j
            (if boxSpan (outside d j) (outside a j) < 2 * a j then
              ordering (outside d j) (outside a j) else Equiv.refl _) i)) ≤ _
          rw [ite_eq_right hpeel, deviation_appendPermutation]
          simp only [Equiv.refl_apply]
          rw [hcap]
          linarith

theorem mixedPlace_castSucc {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin n) :
    PESS.RankWindow.mixedPlace d i.castSucc =
      PESS.RankWindow.mixedPlace (fun k : Fin n => d k.castSucc) i := by
  unfold PESS.RankWindow.mixedPlace
  rw [← PESS.MixedRadix.prefix_product, ← PESS.MixedRadix.prefix_product]
  rfl

theorem mixedPlace_last {n : ℕ} (d : Fin (n + 1) → ℕ) :
    PESS.RankWindow.mixedPlace d (Fin.last n) =
      (boxPopulation (fun k : Fin n => d k.castSucc) : ℤ) := by
  unfold PESS.RankWindow.mixedPlace
  rw [← PESS.MixedRadix.prefix_product]
  rfl

/-- The recursively evaluated cost is exactly the manuscript's weighted
mixed-radix deviation, rather than a substitute complexity measure. -/
theorem deviation_eq_amplitude {n : ℕ} (d a : Fin n → ℕ) :
    deviation d a = PESS.RankWindow.amplitude d (fun i => (a i : ℤ))
      (PESS.RankWindow.mixedPlace d) := by
  induction n with
  | zero => simp [deviation, PESS.RankWindow.amplitude]
  | succ n ih =>
      rw [deviation]
      unfold PESS.RankWindow.amplitude
      rw [Fin.sum_univ_castSucc]
      simp only [PESS.RankWindow.capacity, mixedPlace_castSucc, mixedPlace_last]
      have h := ih (fun i : Fin n => d i.castSucc) (fun i : Fin n => a i.castSucc)
      exact congrArg (fun z => z +
        ((d (Fin.last n) - 1 : ℕ) : ℤ) *
          |(a (Fin.last n) : ℤ) - (boxPopulation (fun i : Fin n => d i.castSucc) : ℤ)|) h

/-- The complete numerical assertion of the manuscript's stability lemma
for the concrete deterministic ordering returned by `ordering`. -/
theorem ordering_amplitude_bound {n : ℕ} (d a : Fin n → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i) :
    PESS.RankWindow.amplitude (fun i => d (ordering d a i))
      (fun i => (a (ordering d a i) : ℤ))
      (PESS.RankWindow.mixedPlace (fun i => d (ordering d a i))) ≤
      17 * (boxDefect d a : ℤ) := by
  rw [← deviation_eq_amplitude]
  exact ordering_stability d a hd ha

theorem deviation_span_gap {n : ℕ} (d a : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    |((boxSpan d a : ℤ) + 1) - (boxPopulation d : ℤ)| ≤ deviation d a := by
  induction n with
  | zero => simp [boxSpan, boxPopulation, deviation]
  | succ n ih =>
      let d' := fun i : Fin n => d i.castSucc
      let a' := fun i : Fin n => a i.castSucc
      have hp := ih d' a' (fun i => hd i.castSucc)
      have hcap : ((d (Fin.last n) - 1 : ℕ) : ℤ) = (d (Fin.last n) : ℤ) - 1 := by
        have := hd (Fin.last n); omega
      have houtd : outside d (Fin.last n) = d' := by
        funext i
        simp [outside, d']
      have houta : outside a (Fin.last n) = a' := by
        funext i
        simp [outside, a']
      have hspan : boxSpan d a = (d (Fin.last n) - 1) * a (Fin.last n) + boxSpan d' a' := by
        rw [← houtd, ← houta]
        exact span_split d a (Fin.last n)
      have hpop : boxPopulation d = d (Fin.last n) * boxPopulation d' := by
        rw [← houtd]
        exact population_split d (Fin.last n)
      have hid : (boxSpan d a : ℤ) + 1 - (boxPopulation d : ℤ) =
          ((boxSpan d' a' : ℤ) + 1 - (boxPopulation d' : ℤ)) +
          ((d (Fin.last n) - 1 : ℕ) : ℤ) *
            ((a (Fin.last n) : ℤ) - (boxPopulation d' : ℤ)) := by
        rw [hspan, hpop]
        push_cast
        rw [hcap]
        ring
      rw [hid]
      calc
        _ ≤ |(boxSpan d' a' : ℤ) + 1 - (boxPopulation d' : ℤ)| +
            |((d (Fin.last n) - 1 : ℕ) : ℤ) *
              ((a (Fin.last n) : ℤ) - (boxPopulation d' : ℤ))| := abs_add_le _ _
        _ ≤ deviation d' a' + ((d (Fin.last n) - 1 : ℕ) : ℤ) *
            |(a (Fin.last n) : ℤ) - (boxPopulation d' : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          exact add_le_add hp le_rfl
        _ = deviation d a := rfl

def boxExcess {n : ℕ} (d a : Fin n → ℕ) : ℕ :=
  boxPopulation d - (boxSupport d a).card

/-- Under the strict integer pigeonhole promise, the same executed ordering
has the visible positive certificate `1 ≤ A < 34F`. -/
theorem ordering_pigeonhole_certificate {n : ℕ} (d a : Fin n → ℕ)
    (hd : ∀ i, 2 ≤ d i) (ha : ∀ i, 0 < a i)
    (hpess : boxSpan d a + 1 < boxPopulation d) :
    1 ≤ deviation (fun i => d (ordering d a i)) (fun i => a (ordering d a i)) ∧
      deviation (fun i => d (ordering d a i)) (fun i => a (ordering d a i)) <
        34 * (boxExcess d a : ℤ) := by
  have hgap := deviation_span_gap (fun i => d (ordering d a i))
    (fun i => a (ordering d a i))
    (fun i => le_trans (by decide : 1 ≤ 2) (hd (ordering d a i)))
  rw [span_permutation, population_permutation] at hgap
  have hneg : (boxSpan d a : ℤ) + 1 - (boxPopulation d : ℤ) < 0 := by omega
  rw [abs_of_neg hneg] at hgap
  have hstab := ordering_stability d a hd ha
  have hD := boxDefect_card_identity d a
  have hR := support_card_le_population d a
  have hF : (boxExcess d a : ℤ) = (boxPopulation d : ℤ) - ((boxSupport d a).card : ℤ) := by
    exact Int.ofNat_sub hR
  constructor
  · omega
  · rw [hF]
    omega

end PESS.StabilityOrdering
