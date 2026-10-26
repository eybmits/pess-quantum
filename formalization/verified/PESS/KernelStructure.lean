module

public import PESS.StabilityOrdering
public import PESS.KernelLifting
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-!
# Prefix arithmetic for the small modular kernel

All prefix spans and products below are computed from the actual input.
The deviation estimates control arbitrary signed combinations whose
coordinate coefficients stay within the digit capacities.
-/

open scoped BigOperators

namespace PESS.KernelStructure

open PESS.StabilityFourier PESS.StabilityProfile PESS.StabilityOrdering
open PESS.CarryCore

variable {m : ℕ}

def place (d : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∏ h ∈ Finset.univ.filter (fun h => h < i), d h

def prefixSum (f : Fin m → ℤ) (i : Fin m) : ℤ :=
  ∑ h ∈ Finset.univ.filter (fun h => h < i), f h

def eta (d a : Fin m → ℕ) (i : Fin m) : ℤ := (a i : ℤ) - (place d i : ℤ)

def A (d a : Fin m → ℕ) : ℤ := deviation d a

theorem A_formula (d a : Fin m → ℕ) :
    A d a = ∑ i, ((d i - 1 : ℕ) : ℤ) * |eta d a i| := by
  rw [A, deviation_eq_amplitude]
  rfl

theorem place_positive (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (i : Fin m) :
    0 < place d i := by
  apply Finset.prod_pos
  intro h hh
  exact lt_of_lt_of_le (by decide : 0 < 1) (hd h)

theorem full_reference_span (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) :
    boxSpan d (place d) + 1 = boxPopulation d := by
  have hz : deviation d (place d) = 0 := by
    rw [deviation_eq_amplitude]
    simp [PESS.RankWindow.amplitude, PESS.RankWindow.mixedPlace, place]
  have h := deviation_span_gap d (place d) hd
  rw [hz] at h
  have heq := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  omega

theorem prefixSum_eq_finite_sum (f : Fin m → ℤ) (i : Fin m) :
    prefixSum f i = ∑ j : Fin i.val, f (Fin.castLE i.is_lt.le j) := by
  symm
  apply Finset.sum_bij (fun j _ => Fin.castLE i.is_lt.le j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.isLt
  · intro j hj k hk heq
    exact Fin.ext (congrArg (fun q : Fin m => q.val) heq)
  · intro j hj
    have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hji⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j hj
    rfl

theorem place_restrict (d : Fin m → ℕ) (i : Fin m) (j : Fin i.val) :
    place d (Fin.castLE i.is_lt.le j) =
      place (fun k : Fin i.val => d (Fin.castLE i.is_lt.le k)) j := by
  unfold place
  rw [← PESS.MixedRadix.prefix_product, ← PESS.MixedRadix.prefix_product]
  rfl

/-- The complete reference span below a coordinate is its place value minus one. -/
theorem prefix_reference_span (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (i : Fin m) :
    prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * (place d h : ℤ)) i = (place d i : ℤ) - 1 := by
  rw [prefixSum_eq_finite_sum]
  let d' := fun k : Fin i.val => d (Fin.castLE i.is_lt.le k)
  have h := full_reference_span d' (fun k => hd (Fin.castLE i.is_lt.le k))
  have hp : boxPopulation d' = place d i := by
    exact PESS.MixedRadix.prefix_product d i
  rw [hp] at h
  have heq : (∑ j : Fin i.val,
      ((d (Fin.castLE i.is_lt.le j) - 1 : ℕ) : ℤ) *
        (place d (Fin.castLE i.is_lt.le j) : ℤ)) = (boxSpan d' (place d') : ℤ) := by
    simp_rw [place_restrict]
    simp [boxSpan, d']
  rw [heq]
  omega

/-- Every signed coefficient vector within the original capacities has
deviation at most the single visible certificate `A`. -/
theorem deviation_combination_bound (d a : Fin m → ℕ) (c : Fin m → ℤ)
    (hc : ∀ i, |c i| ≤ ((d i - 1 : ℕ) : ℤ)) :
    |∑ i, c i * eta d a i| ≤ A d a := by
  rw [A_formula]
  calc
    |∑ i, c i * eta d a i| ≤ ∑ i, |c i * eta d a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((d i - 1 : ℕ) : ℤ) * |eta d a i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

def prefixSpan (d a : Fin m → ℕ) (i : Fin m) : ℤ :=
  prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * (a h : ℤ)) i

def prefixSlack (d a : Fin m → ℕ) (i : Fin m) : ℤ :=
  prefixSpan d a i - ((place d i : ℤ) - 1)

theorem prefixSlack_eq (d a : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (i : Fin m) :
    prefixSlack d a i = prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * eta d a h) i := by
  rw [prefixSlack, ← prefix_reference_span d hd i]
  unfold prefixSpan prefixSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  unfold eta
  ring

theorem prefixSlack_bound (d a : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (i : Fin m) :
    |prefixSlack d a i| ≤ A d a := by
  rw [prefixSlack_eq d a hd i]
  have h := deviation_combination_bound d a
    (fun h => if h < i then ((d h - 1 : ℕ) : ℤ) else 0) (fun h => by
      split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg _)])
  simpa only [prefixSum, Finset.sum_filter, ite_mul, zero_mul] using h

theorem coordinate_deviation_bound (d a : Fin m → ℕ) (i : Fin m) :
    ((d i - 1 : ℕ) : ℤ) * |eta d a i| ≤ A d a := by
  rw [A_formula]
  exact Finset.single_le_sum
    (f := fun h => ((d h - 1 : ℕ) : ℤ) * |eta d a h|)
    (fun h hh => mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

def truncatedSpan (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) : ℤ :=
  prefixSpan d a i + ((t - 1 : ℕ) : ℤ) * (a i : ℤ)

def truncatedSlack (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) : ℤ :=
  truncatedSpan d a i t - (((place d i * t : ℕ) : ℤ) - 1)

theorem truncatedSlack_eq (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) (ht : 1 ≤ t) :
    truncatedSlack d a i t = prefixSlack d a i + ((t - 1 : ℕ) : ℤ) * eta d a i := by
  unfold truncatedSlack truncatedSpan prefixSlack eta
  have htcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  push_cast
  rw [htcast]
  ring

theorem truncatedSlack_bound (d a : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (i : Fin m) (t : ℕ) (ht : 1 ≤ t) (htd : t ≤ d i) :
    |truncatedSlack d a i t| ≤ A d a := by
  rw [truncatedSlack_eq d a i t ht, prefixSlack_eq d a hd i]
  let c := fun h => if h < i then ((d h - 1 : ℕ) : ℤ)
    else if h = i then ((t - 1 : ℕ) : ℤ) else 0
  have hc : ∀ h, |c h| ≤ ((d h - 1 : ℕ) : ℤ) := by
    intro h
    dsimp [c]
    split_ifs with hlo heq
    · simp
    · subst h
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    · simp
  have hh := deviation_combination_bound d a c hc
  have heq : (∑ h, c h * eta d a h) =
      prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * eta d a h) i +
        ((t - 1 : ℕ) : ℤ) * eta d a i := by
    have he (h : Fin m) : c h * eta d a h =
        (if h < i then ((d h - 1 : ℕ) : ℤ) * eta d a h else 0) +
        (if h = i then ((t - 1 : ℕ) : ℤ) * eta d a h else 0) := by
      dsimp [c]
      split_ifs <;> simp_all
    simp_rw [he, Finset.sum_add_distrib]
    simp [prefixSum, Finset.sum_filter]
  rwa [heq] at hh

theorem prefixSum_split (f : Fin m → ℤ) (i j : Fin m) (hij : i < j) :
    prefixSum f j = prefixSum f i + f i +
      ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j), f h := by
  have he (h : Fin m) : (if h < j then f h else 0) =
      (if h < i then f h else 0) + (if h = i then f h else 0) +
        (if i < h ∧ h < j then f h else 0) := by
    split_ifs <;> simp_all <;> omega
  unfold prefixSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun h hh => he h)]
  simp [Finset.sum_add_distrib]

def completePlace (d : Fin m → ℕ) (i : Fin m) : ℕ := place d i * d i

theorem completePlace_eq (d : Fin m → ℕ) (i : Fin m) :
    completePlace d i = ∏ h ∈ Finset.univ.filter (fun h => h ≤ i), d h := by
  have hs : Finset.univ.filter (fun h : Fin m => h ≤ i) =
      insert i (Finset.univ.filter (fun h => h < i)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [hs, Finset.prod_insert (by simp)]
  simp [completePlace, place, Nat.mul_comm]

theorem place_zero {n : ℕ} (d : Fin (n + 1) → ℕ) : place d 0 = 1 := by
  simp [place]

theorem place_succ {n : ℕ} (d : Fin (n + 1) → ℕ) (i : Fin n) :
    place d i.succ = completePlace d i.castSucc := by
  rw [completePlace_eq]
  unfold place
  congr 1

theorem completePlace_last {n : ℕ} (d : Fin (n + 1) → ℕ) :
    completePlace d (Fin.last n) = boxPopulation d := by
  rw [completePlace_eq]
  have hs : Finset.univ.filter (fun h : Fin (n + 1) => h ≤ Fin.last n) = Finset.univ := by
    ext h
    simp
    exact Fin.le_last h
  rw [hs]
  rfl

def crossingSet {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => B ≤ completePlace d i)

theorem crossingSet_nonempty {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) : (crossingSet d B).Nonempty := by
  refine ⟨Fin.last n, ?_⟩
  simpa [crossingSet, completePlace_last] using hB

/-- The first completed prefix reaching the requested visible scale. -/
def firstCrossing {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) : Fin (n + 1) :=
  (crossingSet d B).min' (crossingSet_nonempty d B hB)

theorem firstCrossing_reaches {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) :
    B ≤ completePlace d (firstCrossing d B hB) := by
  have h := Finset.min'_mem (crossingSet d B) (crossingSet_nonempty d B hB)
  exact (Finset.mem_filter.mp h).2

theorem before_firstCrossing {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) (j : Fin (n + 1)) (hj : j < firstCrossing d B hB) :
    completePlace d j < B := by
  by_contra! hbad
  have hjmem : j ∈ crossingSet d B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  have hh := Finset.min'_le (crossingSet d B) j hjmem
  change firstCrossing d B hB ≤ j at hh
  exact (not_le_of_gt hj) hh

theorem firstCrossing_before {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) (hB1 : 1 < B) :
    place d (firstCrossing d B hB) < B := by
  generalize heq : firstCrossing d B hB = i
  have hm : ∀ j, j < i → completePlace d j < B := by
    intro j hj
    apply before_firstCrossing d B hB j
    rwa [heq]
  clear heq
  revert hm
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hm
    simpa [place_zero] using hB1
  · intro hm
    rw [place_succ]
    exact hm j.castSucc (by change j.val < j.val + 1; omega)

def crossingDigits (B P : ℕ) : ℕ := B ⌈/⌉ P

/-- The partial digit cut has exactly the advertised population bounds. -/
theorem crossingDigits_bounds (B P d : ℕ) (hP : 0 < P) (hPB : P < B) (hBd : B ≤ P * d) :
    2 ≤ crossingDigits B P ∧ crossingDigits B P ≤ d ∧
      B ≤ P * crossingDigits B P ∧ P * crossingDigits B P < B + P := by
  have hlo : B ≤ P * crossingDigits B P := by
    exact (ceilDiv_le_iff_le_mul hP).mp le_rfl
  have hhi : crossingDigits B P ≤ d := (ceilDiv_le_iff_le_mul hP).mpr hBd
  have ht : 2 ≤ crossingDigits B P := by
    by_contra! hbad
    have hle : crossingDigits B P ≤ 1 := by omega
    have hb : B ≤ P * 1 := (ceilDiv_le_iff_le_mul hP).mp hle
    omega
  have hdiv := Nat.div_mul_le_self (B + P - 1) P
  change (B + P - 1) / P * P ≤ B + P - 1 at hdiv
  have hlast : P * crossingDigits B P < B + P := by
    unfold crossingDigits
    rw [Nat.ceilDiv_eq_add_pred_div]
    rw [Nat.mul_comm]
    omega
  exact ⟨ht, hhi, hlo, hlast⟩

/-- Numerical bound in the negative-deviation kernel branch. -/
theorem negative_branch_arithmetic (P d a W E : ℤ)
    (hP : 1 ≤ P) (hd : 2 ≤ d) (hE : 1 ≤ E) (hscale : 8 * E ≤ P * d)
    (hneg : a < P) (hdev : (d - 1) * (P - a) ≤ E)
    (hW : W ≤ P - 1 + E) : W < d * a := by
  have hdelta : d * (P - a) ≤ 2 * E := by
    have hm := mul_nonneg (show 0 ≤ d - 2 by omega) (show 0 ≤ P - a by omega)
    nlinarith
  have href : 4 * E ≤ (d - 1) * P := by
    have hm := mul_nonneg (show 0 ≤ d - 2 by omega) (show 0 ≤ P by omega)
    nlinarith
  nlinarith

def completedSlack (d a : Fin m → ℕ) (i : Fin m) : ℤ :=
  prefixSlack d a i + ((d i - 1 : ℕ) : ℤ) * eta d a i

theorem completedSlack_ge_truncated (d a : Fin m → ℕ) (i : Fin m) (t : ℕ)
    (ht : 1 ≤ t) (htd : t ≤ d i) (heta : 0 ≤ eta d a i) :
    truncatedSlack d a i t ≤ completedSlack d a i := by
  rw [truncatedSlack_eq d a i t ht]
  unfold completedSlack
  have hc : ((t - 1 : ℕ) : ℤ) ≤ ((d i - 1 : ℕ) : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_right hc heta
  omega

theorem prefixSum_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin n) :
    prefixSum f i.succ = prefixSum f i.castSucc + f i.castSucc := by
  have hh := prefixSum_split f i.castSucc i.succ (by change i.val < i.val + 1; omega)
  have he : Finset.univ.filter (fun h : Fin (n + 1) => i.castSucc < h ∧ h < i.succ) = ∅ := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    change ¬(i.val < h.val ∧ h.val < i.val + 1)
    omega
  simpa only [he, Finset.sum_empty, add_zero] using hh

theorem prefixSlack_succ {n : ℕ} (d a : Fin (n + 1) → ℕ) (hd : ∀ i, 1 ≤ d i) (i : Fin n) :
    prefixSlack d a i.succ = completedSlack d a i.castSucc := by
  rw [prefixSlack_eq d a hd, prefixSum_succ]
  unfold completedSlack
  rw [prefixSlack_eq d a hd]

theorem completedSlack_last {n : ℕ} (d a : Fin (n + 1) → ℕ) (hd : ∀ i, 1 ≤ d i) :
    completedSlack d a (Fin.last n) = (boxSpan d a : ℤ) - ((boxPopulation d : ℤ) - 1) := by
  unfold completedSlack
  rw [prefixSlack_eq d a hd, prefixSum_eq_finite_sum]
  have hs : (∑ i : Fin n, ((d i.castSucc - 1 : ℕ) : ℤ) * eta d a i.castSucc) +
      ((d (Fin.last n) - 1 : ℕ) : ℤ) * eta d a (Fin.last n) =
      ∑ i, ((d i - 1 : ℕ) : ℤ) * eta d a i := by
    exact (Fin.sum_univ_castSucc (fun i => ((d i - 1 : ℕ) : ℤ) * eta d a i)).symm
  change (∑ i : Fin n, ((d i.castSucc - 1 : ℕ) : ℤ) * eta d a i.castSucc) + _ = _
  rw [hs]
  have href := full_reference_span d hd
  unfold eta
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hact : (∑ i, ((d i - 1 : ℕ) : ℤ) * (a i : ℤ)) = (boxSpan d a : ℤ) := by
    simp [boxSpan]
  have href' : (∑ i, ((d i - 1 : ℕ) : ℤ) * (place d i : ℤ)) =
      (boxPopulation d : ℤ) - 1 := by
    have hcast : (∑ i, ((d i - 1 : ℕ) : ℤ) * (place d i : ℤ)) =
        (boxSpan d (place d) : ℤ) := by simp [boxSpan]
    rw [hcast]
    omega
  rw [hact, href']

theorem selector_slack_identity (d a : Fin m → ℕ) (i j : Fin m) (t : ℕ)
    (hij : i < j) (ht : 1 ≤ t) (htd : t ≤ d i) :
    PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i j t -
      ((place d i * t : ℕ) : ℤ) = eta d a j - (prefixSlack d a j - truncatedSlack d a i t) := by
  have hs := prefixSum_split (fun h => ((d h - 1 : ℕ) : ℤ) * (a h : ℤ)) i j hij
  have hcap : ((d i - 1 : ℕ) : ℤ) = (d i : ℤ) - 1 := by omega
  have htcap : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hsub : ((d i - t : ℕ) : ℤ) = (d i : ℤ) - (t : ℤ) := by omega
  unfold PESS.KernelLifting.selectorWeight
  rw [weightedSum_beforeOffset]
  unfold eta prefixSlack truncatedSlack truncatedSpan prefixSpan
  simp only [mul_comm ((a i : ℤ))]
  have hmiddle : (∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j),
      (a h : ℤ) * ((d h - 1 : ℕ) : ℤ)) =
      ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j),
        ((d h - 1 : ℕ) : ℤ) * (a h : ℤ) := by
    apply Finset.sum_congr rfl
    intro h hh
    ring
  rw [hcap] at hs
  rw [hmiddle, htcap, hsub]
  push_cast
  nlinarith

/-- The selector differs from the truncated population by at most `A`. -/
theorem selector_deviation_bound (d a : Fin m → ℕ) (hd : ∀ h, 2 ≤ d h)
    (i j : Fin m) (t : ℕ) (hij : i < j) (ht : 1 ≤ t) (htd : t ≤ d i) :
    |PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i j t -
      ((place d i * t : ℕ) : ℤ)| ≤ A d a := by
  have hd1 : ∀ h, 1 ≤ d h := fun h => le_trans (by decide) (hd h)
  rw [selector_slack_identity d a i j t hij ht htd,
    prefixSlack_eq d a hd1 j, truncatedSlack_eq d a i t ht, prefixSlack_eq d a hd1 i]
  rw [prefixSum_split _ i j hij]
  let c := fun h => if h = j then (1 : ℤ) else if h = i then -((d i - t : ℕ) : ℤ)
    else if i < h ∧ h < j then -((d h - 1 : ℕ) : ℤ) else 0
  have hc : ∀ h, |c h| ≤ ((d h - 1 : ℕ) : ℤ) := by
    intro h
    dsimp [c]
    split_ifs with hej hei hmid
    · subst h
      have := hd j
      simp
      omega
    · subst h
      simp
      omega
    · simp
    · simp
  have hbound := deviation_combination_bound d a c hc
  have hsum : (∑ h, c h * eta d a h) =
      eta d a j - ((d i - t : ℕ) : ℤ) * eta d a i -
        ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j),
          ((d h - 1 : ℕ) : ℤ) * eta d a h := by
    have he (h : Fin m) : c h * eta d a h =
        (if h = j then eta d a h else 0) -
        (if h = i then ((d i - t : ℕ) : ℤ) * eta d a h else 0) -
        (if i < h ∧ h < j then ((d h - 1 : ℕ) : ℤ) * eta d a h else 0) := by
      dsimp [c]
      split_ifs <;> simp_all <;> ring
    simp_rw [he, Finset.sum_sub_distrib]
    simp [Finset.sum_filter]
  rw [hsum] at hbound
  have heq : eta d a j -
      (prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * eta d a h) i +
        ((d i - 1 : ℕ) : ℤ) * eta d a i +
        ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j), ((d h - 1 : ℕ) : ℤ) * eta d a h -
        (prefixSum (fun h => ((d h - 1 : ℕ) : ℤ) * eta d a h) i +
          ((t - 1 : ℕ) : ℤ) * eta d a i)) =
      eta d a j - ((d i - t : ℕ) : ℤ) * eta d a i -
        ∑ h ∈ Finset.univ.filter (fun h => i < h ∧ h < j), ((d h - 1 : ℕ) : ℤ) * eta d a h := by
    have hc : ((d i - 1 : ℕ) : ℤ) - ((t - 1 : ℕ) : ℤ) = ((d i - t : ℕ) : ℤ) := by omega
    rw [← hc]
    ring
  rwa [heq]

def slackCrossSet (d a : Fin m → ℕ) (i : Fin m) (e : ℤ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => i < j ∧ completedSlack d a j < e)

theorem slackCrossSet_nonempty {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (hd : ∀ i, 1 ≤ d i) (i : Fin (n + 1)) (e : ℤ)
    (hpess : boxSpan d a + 1 < boxPopulation d) (he : 0 ≤ e)
    (hi : e ≤ completedSlack d a i) : (slackCrossSet d a i e).Nonempty := by
  have hlast : completedSlack d a (Fin.last n) < e := by
    rw [completedSlack_last d a hd]
    omega
  have hil : i < Fin.last n := by
    have hle := Fin.le_last i
    by_contra! hbad
    have heq : i = Fin.last n := le_antisymm hle hbad
    rw [heq] at hi
    omega
  exact ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hlast⟩⟩

def firstSlackCrossing (d a : Fin m → ℕ) (i : Fin m) (e : ℤ)
    (hne : (slackCrossSet d a i e).Nonempty) : Fin m :=
  (slackCrossSet d a i e).min' hne

theorem firstSlackCrossing_mem (d a : Fin m → ℕ) (i : Fin m) (e : ℤ)
    (hne : (slackCrossSet d a i e).Nonempty) :
    i < firstSlackCrossing d a i e hne ∧
      completedSlack d a (firstSlackCrossing d a i e hne) < e := by
  have h := Finset.min'_mem (slackCrossSet d a i e) hne
  exact (Finset.mem_filter.mp h).2

theorem before_firstSlackCrossing (d a : Fin m → ℕ) (i : Fin m) (e : ℤ)
    (hne : (slackCrossSet d a i e).Nonempty) (k : Fin m)
    (hik : i < k) (hkj : k < firstSlackCrossing d a i e hne) :
    e ≤ completedSlack d a k := by
  by_contra! hbad
  have hk : k ∈ slackCrossSet d a i e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hbad⟩
  have h := Finset.min'_le (slackCrossSet d a i e) k hk
  change firstSlackCrossing d a i e hne ≤ k at h
  exact (not_le_of_gt hkj) h

theorem prefixSlack_before_cross {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (hd : ∀ i, 1 ≤ d i) (i j : Fin (n + 1)) (e : ℤ)
    (hij : i < j) (hi : e ≤ completedSlack d a i)
    (hmid : ∀ k, i < k → k < j → e ≤ completedSlack d a k) :
    e ≤ prefixSlack d a j := by
  cases j using Fin.cases with
  | zero =>
      have hzero : ¬ i < 0 := by simp
      exact False.elim (hzero hij)
  | succ k =>
      rw [prefixSlack_succ d a hd k]
      have hik : i ≤ k.castSucc := by
        change i.val ≤ k.val
        change i.val < k.val + 1 at hij
        omega
      rcases lt_or_eq_of_le hik with hlt | heq
      · exact hmid k.castSucc hlt (by change k.val < k.val + 1; omega)
      · simpa only [heq] using hi

/-- The first genuine slack crossing makes the selector strictly smaller
than the truncated population, with its predecessor condition proved. -/
theorem selected_selector_lt {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (hd : ∀ i, 1 ≤ d i) (i : Fin (n + 1)) (t : ℕ)
    (ht : 1 ≤ t) (htd : t ≤ d i)
    (hi : truncatedSlack d a i t ≤ completedSlack d a i)
    (hne : (slackCrossSet d a i (truncatedSlack d a i t)).Nonempty) :
    PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i
      (firstSlackCrossing d a i (truncatedSlack d a i t) hne) t <
      ((place d i * t : ℕ) : ℤ) := by
  let j := firstSlackCrossing d a i (truncatedSlack d a i t) hne
  obtain ⟨hij, hafter⟩ := firstSlackCrossing_mem d a i (truncatedSlack d a i t) hne
  have hbefore : truncatedSlack d a i t ≤ prefixSlack d a j :=
    prefixSlack_before_cross d a hd i j _ hij hi
      (fun k hik hkj => before_firstSlackCrossing d a i _ hne k hik hkj)
  have hneg : eta d a j < 0 := by
    by_contra! hnonneg
    have hm := mul_nonneg (Int.natCast_nonneg (d j - 1)) hnonneg
    change prefixSlack d a j + ((d j - 1 : ℕ) : ℤ) * eta d a j < truncatedSlack d a i t at hafter
    omega
  have hs := selector_slack_identity d a i j t hij ht htd
  change PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i j t < _
  omega

/-- Complete arithmetic certificate for the carry-based modular kernel. -/
theorem selected_selector_bounds {n : ℕ} (d a : Fin (n + 1) → ℕ)
    (hd : ∀ i, 2 ≤ d i) (i : Fin (n + 1)) (t : ℕ)
    (ht : 1 ≤ t) (htd : t ≤ d i) (hA : 1 ≤ A d a)
    (hscale : 8 * A d a ≤ ((place d i * t : ℕ) : ℤ))
    (hi : truncatedSlack d a i t ≤ completedSlack d a i)
    (hne : (slackCrossSet d a i (truncatedSlack d a i t)).Nonempty) :
    let j := firstSlackCrossing d a i (truncatedSlack d a i t) hne
    let c := PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i j t
    i < j ∧ 0 < c ∧ c < ((place d i * t : ℕ) : ℤ) ∧ truncatedSpan d a i t < 2 * c := by
  let j := firstSlackCrossing d a i (truncatedSlack d a i t) hne
  let c := PESS.KernelLifting.selectorWeight (fun h => (a h : ℤ)) d i j t
  obtain ⟨hij, hafter⟩ := firstSlackCrossing_mem d a i (truncatedSlack d a i t) hne
  have hd1 : ∀ h, 1 ≤ d h := fun h => le_trans (by decide) (hd h)
  have hlt := selected_selector_lt d a hd1 i t ht htd hi hne
  have hdev := selector_deviation_bound d a hd i j t hij ht htd
  have hlo : ((place d i * t : ℕ) : ℤ) - A d a ≤ c := by
    have h := (abs_le.mp hdev).1
    dsimp [c]
    omega
  have hslack := (abs_le.mp (truncatedSlack_bound d a hd1 i t ht htd)).2
  have hW : truncatedSpan d a i t ≤ ((place d i * t : ℕ) : ℤ) - 1 + A d a := by
    unfold truncatedSlack at hslack
    omega
  obtain ⟨hc0, hcL, hWc⟩ := PESS.KernelLifting.kernel_modulus_arithmetic hA hscale hlo hlt hW
  exact ⟨hij, hc0, hcL, hWc⟩

end PESS.KernelStructure
