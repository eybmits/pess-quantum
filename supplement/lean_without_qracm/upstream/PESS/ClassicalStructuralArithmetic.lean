module

public import PESS.ClassicalOrdering
public import PESS.StabilityDispatch

@[expose] public section

/-!
# Counted scalar arithmetic and coordinate scans for structural reductions

Prefix products, deviation, prefix slacks, and the first successful
coordinate scan are evaluated from the stored input arrays.  The scan
returns the exact minimum used by the structural constructors.
-/

namespace PESS.ClassicalStructuralArithmetic

open scoped BigOperators
open ClassicalCoordinates ClassicalRecovery KernelStructure StabilityFourier StabilityProfile

set_option maxHeartbeats 1500000

variable {m : ℕ}

def population (d : Fin m → ℕ) : Run ℕ := product (List.ofFn d)

theorem population_value (d : Fin m → ℕ) : (population d).value = boxPopulation d := by
  simp only [population, product_value, List.prod_ofFn, boxPopulation]

theorem population_cost (d : Fin m → ℕ) : (population d).cost = 3 * m := by
  rw [population, product_cost, List.length_ofFn]

def deviationTerm (d a : Fin m → ℕ) (i : Fin m) : Run ℤ :=
  let P := prefixProduct d i
  ⟨((d i - 1 : ℕ) : ℤ) * |(a i : ℤ) - (P.value : ℤ)|,
    P.trace ++ [.read, .subtract, .read, .subtract, .compare, .subtract, .multiply, .write]⟩

theorem deviationTerm_value (d a : Fin m → ℕ) (i : Fin m) :
    (deviationTerm d a i).value = ((d i - 1 : ℕ) : ℤ) * |eta d a i| := by
  simp only [deviationTerm, prefix_value, eta]

theorem deviationTerm_cost (d a : Fin m → ℕ) (i : Fin m) :
    (deviationTerm d a i).cost = 3 * i.val + 8 := by
  have hp := prefix_cost d i
  simp only [deviationTerm, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def deviation (d a : Fin m → ℕ) : Run ℤ :=
  let terms := collect (deviationTerm d a)
  let total := signedSum (List.ofFn terms.value)
  ⟨total.value, terms.trace ++ total.trace⟩

theorem deviation_value (d a : Fin m → ℕ) : (deviation d a).value = A d a := by
  simp only [deviation, signedSum_value, List.sum_ofFn, collect, deviationTerm_value, A_formula]

theorem deviation_cost (d a : Fin m → ℕ) : (deviation d a).cost ≤ m * (3 * m + 11) := by
  have ht : (collect (deviationTerm d a)).cost ≤ m * (3 * m + 8) := by
    apply collect_cost_le
    intro i
    rw [deviationTerm_cost]
    have := i.isLt
    omega
  have hs := signedSum_cost (List.ofFn (collect (deviationTerm d a)).value)
  simp only [List.length_ofFn] at hs
  simp only [deviation, Run.cost, List.length_append] at *
  nlinarith

def spanBefore (d a : Fin m → ℕ) (i : Fin m) : Run ℤ :=
  let result := ClassicalOrdering.span
    (fun j : Fin i.val => d (Fin.castLE i.isLt.le j))
    (fun j : Fin i.val => a (Fin.castLE i.isLt.le j))
  ⟨result.value, result.trace⟩

theorem spanBefore_value (d a : Fin m → ℕ) (i : Fin m) :
    (spanBefore d a i).value = prefixSpan d a i := by
  simp only [spanBefore, ClassicalOrdering.span_value, boxSpan, Nat.cast_sum, Nat.cast_mul,
    prefixSpan, prefixSum_eq_finite_sum]

theorem spanBefore_cost (d a : Fin m → ℕ) (i : Fin m) :
    (spanBefore d a i).cost = 8 * i.val := by
  exact ClassicalOrdering.span_cost _ _

def etaRun (d a : Fin m → ℕ) (i : Fin m) : Run ℤ :=
  let P := prefixProduct d i
  ⟨(a i : ℤ) - (P.value : ℤ), P.trace ++ [.read, .subtract, .write]⟩

theorem etaRun_value (d a : Fin m → ℕ) (i : Fin m) : (etaRun d a i).value = eta d a i := by
  simp only [etaRun, prefix_value, eta]

theorem etaRun_cost (d a : Fin m → ℕ) (i : Fin m) : (etaRun d a i).cost = 3 * i.val + 3 := by
  have hp := prefix_cost d i
  simp only [etaRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def truncatedSpanRun (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) : Run ℤ :=
  let W := spanBefore d a i
  ⟨W.value + ((t - 1 : ℕ) : ℤ) * (a i : ℤ),
    W.trace ++ [.read, .subtract, .read, .multiply, .add, .write]⟩

theorem truncatedSpanRun_value (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    (truncatedSpanRun d a i t).value = truncatedSpan d a i t := by
  simp only [truncatedSpanRun, spanBefore_value, truncatedSpan]

theorem truncatedSpanRun_cost (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    (truncatedSpanRun d a i t).cost = 8 * i.val + 6 := by
  have hw := spanBefore_cost d a i
  simp only [truncatedSpanRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def truncatedSlackRun (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) : Run ℤ :=
  let W := truncatedSpanRun d a i t
  let P := prefixProduct d i
  ⟨W.value - (((P.value * t : ℕ) : ℤ) - 1),
    W.trace ++ P.trace ++ [.multiply, .subtract, .subtract, .write]⟩

theorem truncatedSlackRun_value (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    (truncatedSlackRun d a i t).value = truncatedSlack d a i t := by
  simp only [truncatedSlackRun, truncatedSpanRun_value, prefix_value, truncatedSlack]

theorem truncatedSlackRun_cost (d a : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    (truncatedSlackRun d a i t).cost = 11 * i.val + 10 := by
  have hw := truncatedSpanRun_cost d a i t
  have hp := prefix_cost d i
  simp only [truncatedSlackRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def completedSlackRun (d a : Fin m → ℕ) (i : Fin m) : Run ℤ :=
  let W := spanBefore d a i
  let P := prefixProduct d i
  ⟨W.value - ((P.value : ℤ) - 1) +
      ((d i - 1 : ℕ) : ℤ) * ((a i : ℤ) - (P.value : ℤ)),
    W.trace ++ P.trace ++ [.subtract, .subtract, .read, .subtract, .read,
      .subtract, .multiply, .add, .write]⟩

theorem completedSlackRun_value (d a : Fin m → ℕ) (i : Fin m) :
    (completedSlackRun d a i).value = completedSlack d a i := by
  simp only [completedSlackRun, spanBefore_value, prefix_value, completedSlack, prefixSlack, eta]

theorem completedSlackRun_cost (d a : Fin m → ℕ) (i : Fin m) :
    (completedSlackRun d a i).cost = 11 * i.val + 9 := by
  have hw := spanBefore_cost d a i
  have hp := prefix_cost d i
  simp only [completedSlackRun, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

/-- Store one masked integer score per coordinate, then scan for the
minimum.  Failed predicates have a score larger than any coordinate. -/
def firstTrue {n : ℕ} (test : Fin (n + 1) → Run Bool) : Run (Fin (n + 1)) :=
  let scores := collect (fun i =>
    (⟨if (test i).value then (i.val : ℤ) else (n + 1 : ℕ),
      (test i).trace ++ [.read, .write]⟩ : Run ℤ))
  let selected := ClassicalOrdering.minimum n scores.value
  ⟨selected.value, scores.trace ++ selected.trace⟩

theorem firstTrue_min {n : ℕ} (test : Fin (n + 1) → Run Bool)
    (hne : (Finset.univ.filter (fun i => (test i).value = true)).Nonempty) :
    (firstTrue test).value = (Finset.univ.filter (fun i => (test i).value = true)).min' hne := by
  let f : Fin (n + 1) → ℤ := fun i => if (test i).value then (i.val : ℤ) else (n + 1 : ℕ)
  let j := (Finset.univ.filter (fun i => (test i).value = true)).min' hne
  have hj : (test j).value = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hmin := StabilityOrdering.minimumIndex_le n f j
  have he : (firstTrue test).value = StabilityOrdering.minimumIndex n f := by
    simp only [firstTrue, ClassicalOrdering.minimum_value, collect]
    rfl
  rw [← he] at hmin
  have hgood : (test (firstTrue test).value).value = true := by
    by_contra hb
    have hb' : (test (firstTrue test).value).value = false := Bool.eq_false_iff.mpr hb
    have hjlt := j.isLt
    simp only [f, hj, hb', Bool.false_eq_true, ↓reduceIte] at hmin
    omega
  have hmem : (firstTrue test).value ∈ Finset.univ.filter (fun i => (test i).value = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
  have hjle := Finset.min'_le _ _ hmem
  change j ≤ (firstTrue test).value at hjle
  simp only [f, hj, hgood, ↓reduceIte] at hmin
  apply Fin.ext
  have hn : (firstTrue test).value.val ≤ j.val := by exact_mod_cast hmin
  exact Nat.le_antisymm hn hjle

theorem firstTrue_cost {n K : ℕ} (test : Fin (n + 1) → Run Bool)
    (htest : ∀i, (test i).cost ≤ K) :
    (firstTrue test).cost ≤ (n + 1) * (K + 8) := by
  have hs : (collect (fun i =>
    (⟨if (test i).value then (i.val : ℤ) else (n + 1 : ℕ),
      (test i).trace ++ [.read, .write]⟩ : Run ℤ))).cost ≤ (n + 1) * (K + 2) := by
    apply collect_cost_le
    intro i
    have hi := htest i
    simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega
  have hm := ClassicalOrdering.minimum_cost n
    (fun i => if (test i).value then (i.val : ℤ) else (n + 1 : ℕ))
  simp only [firstTrue, Run.cost, List.length_append, collect] at hm hs ⊢
  nlinarith

def crossingTest {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ) (i : Fin (n + 1)) : Run Bool :=
  let P := prefixProduct d i
  ⟨decide (B ≤ P.value * d i), P.trace ++ [.read, .multiply, .compare, .write]⟩

theorem crossingTest_value {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ) (i : Fin (n + 1)) :
    (crossingTest d B i).value = decide (B ≤ completePlace d i) := by
  simp only [crossingTest, prefix_value, completePlace]
  rfl

def firstCrossingRun {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ) : Run (Fin (n + 1)) :=
  firstTrue (crossingTest d B)

theorem firstCrossingRun_value {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ)
    (hB : B ≤ boxPopulation d) :
    (firstCrossingRun d B).value = firstCrossing d B hB := by
  have he : Finset.univ.filter (fun i => (crossingTest d B i).value = true) = crossingSet d B := by
    ext i
    simp only [crossingTest_value, crossingSet, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq]
  have hn := crossingSet_nonempty d B hB
  have hs := firstTrue_min (crossingTest d B) (he.symm ▸ hn)
  simpa only [firstCrossingRun, he, firstCrossing] using hs

theorem firstCrossingRun_cost {n : ℕ} (d : Fin (n + 1) → ℕ) (B : ℕ) :
    (firstCrossingRun d B).cost ≤ (n + 1) * (3 * (n + 1) + 12) := by
  apply firstTrue_cost
  intro i
  have hp := prefix_cost d i
  have hi := i.isLt
  simp only [crossingTest, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def slackTest (d a : Fin m → ℕ) (i : Fin m) (e : ℤ) (j : Fin m) : Run Bool :=
  let slack := completedSlackRun d a j
  ⟨decide (i < j ∧ slack.value < e), slack.trace ++ [.compare, .compare, .write]⟩

theorem slackTest_value (d a : Fin m → ℕ) (i : Fin m) (e : ℤ) (j : Fin m) :
    (slackTest d a i e j).value = decide (i < j ∧ completedSlack d a j < e) := by
  simp only [slackTest, completedSlackRun_value]

def firstSlackRun {n : ℕ} (d a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (e : ℤ) :
    Run (Fin (n + 1)) := firstTrue (slackTest d a i e)

theorem firstSlackRun_value {n : ℕ} (d a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (e : ℤ)
    (hne : (slackCrossSet d a i e).Nonempty) :
    (firstSlackRun d a i e).value = firstSlackCrossing d a i e hne := by
  have he : Finset.univ.filter (fun j => (slackTest d a i e j).value = true) = slackCrossSet d a i e := by
    ext j
    simp only [slackTest_value, slackCrossSet, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq]
  have hs := firstTrue_min (slackTest d a i e) (he.symm ▸ hne)
  simpa only [firstSlackRun, he, firstSlackCrossing] using hs

theorem firstSlackRun_cost {n : ℕ} (d a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (e : ℤ) :
    (firstSlackRun d a i e).cost ≤ (n + 1) * (11 * (n + 1) + 20) := by
  apply firstTrue_cost
  intro j
  have hc := completedSlackRun_cost d a j
  have hj := j.isLt
  simp only [slackTest, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def ceilDivide (B P : ℕ) : Run ℕ :=
  ⟨(B + P - 1) / P, [.read, .read, .add, .subtract, .divide, .write]⟩

theorem ceilDivide_value (B P : ℕ) : (ceilDivide B P).value = B ⌈/⌉ P := rfl

theorem ceilDivide_cost (B P : ℕ) : (ceilDivide B P).cost = 6 := rfl

def blockCountRun (d : Fin m → ℕ) (i : Fin m) (k : ℕ) : Run ℕ :=
  let radices := collect (fun j =>
    (⟨if j < i then 1 else if j = i then k else d j,
      [.compare, .compare, .read, .write]⟩ : Run ℕ))
  let N := population radices.value
  ⟨N.value, radices.trace ++ N.trace⟩

theorem blockCountRun_value (d : Fin m → ℕ) (i : Fin m) (b : CorePartition.Scale d i) :
    (blockCountRun d i b.k).value = CorePartition.blockCount d i b := by
  simp only [blockCountRun, population_value, collect, CorePartition.blockCount, CorePartition.macroRadix]
  rfl

theorem blockCountRun_cost (d : Fin m → ℕ) (i : Fin m) (k : ℕ) :
    (blockCountRun d i k).cost = 7 * m := by
  have hr := collect_cost (fun j : Fin m =>
    (⟨if j < i then 1 else if j = i then k else d j,
      [.compare, .compare, .read, .write]⟩ : Run ℕ))
  have hp := population_cost (fun j : Fin m => if j < i then 1 else if j = i then k else d j)
  simp only [Run.cost, List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
  simp only [blockCountRun, Run.cost, List.length_append, collect] at hp hr ⊢
  omega

end PESS.ClassicalStructuralArithmetic
