module

public import PESS.ClassicalRecovery

@[expose] public section

/-!
# Counted constructive ordering with stored permutation arrays

The minimum-score scan and recursive ordering are executed from the input
weights and capacities. Forward and inverse permutations are materialized
as finite tables, so later witness recovery uses constant-time word reads.
The returned permutation is proved equal to `StabilityOrdering.ordering`.
-/

namespace PESS.ClassicalOrdering

open scoped BigOperators
open ClassicalCoordinates StabilityOrdering StabilityFourier StabilityProfile

set_option maxHeartbeats 1500000

/-- Both directions are stored; the equivalence is their correctness proof. -/
structure PermutationTable (n : ℕ) where
  forward : Vector (Fin n) n
  backward : Vector (Fin n) n
  left_inv : ∀i : Fin n, backward[forward[i.val].val] = i
  right_inv : ∀i : Fin n, forward[backward[i.val].val] = i

def PermutationTable.equiv {n : ℕ} (table : PermutationTable n) : Equiv.Perm (Fin n) where
  toFun i := table.forward[i.val]
  invFun i := table.backward[i.val]
  left_inv := table.left_inv
  right_inv := table.right_inv

/-- This constructor is used below only for identity and the explicit
one-coordinate extension, whose actual table-building loops are charged. -/
def tableOfEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : PermutationTable n where
  forward := Vector.ofFn e
  backward := Vector.ofFn e.symm
  left_inv i := by simp
  right_inv i := by simp

theorem tableOfEquiv_correct {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (tableOfEquiv e).equiv = e := by
  apply Equiv.ext
  intro i
  simp [PermutationTable.equiv, tableOfEquiv]

def identity (n : ℕ) : Run (PermutationTable n) :=
  let forward := collect (fun i : Fin n => (⟨i, [.write]⟩ : Run (Fin n)))
  let backward := collect (fun i : Fin n => (⟨i, [.write]⟩ : Run (Fin n)))
  ⟨tableOfEquiv (Equiv.refl _), forward.trace ++ backward.trace⟩

theorem identity_value (n : ℕ) : (identity n).value.equiv = Equiv.refl _ :=
  tableOfEquiv_correct _

theorem identity_cost (n : ℕ) : (identity n).cost = 2 * n := by
  simp [identity, collect, Run.cost, List.length_flatten, List.map_ofFn,
    List.sum_ofFn, Nat.mul_comm]
  omega

/-- Each direction of the extended permutation uses one existing-table read,
finite-index comparisons, one index adjustment, and one output write. -/
def append {n : ℕ} (j : Fin (n + 1)) (p : PermutationTable n) : Run (PermutationTable (n + 1)) :=
  let e := appendPermutation j p.equiv
  let forward := collect (fun i => (⟨e i, [.compare, .read, .compare, .add, .write]⟩ : Run (Fin (n + 1))))
  let backward := collect (fun i => (⟨e.symm i, [.compare, .read, .compare, .subtract, .write]⟩ : Run (Fin (n + 1))))
  ⟨tableOfEquiv e, forward.trace ++ backward.trace⟩

theorem append_value {n : ℕ} (j : Fin (n + 1)) (p : PermutationTable n) :
    (append j p).value.equiv = appendPermutation j p.equiv := tableOfEquiv_correct _

theorem append_cost {n : ℕ} (j : Fin (n + 1)) (p : PermutationTable n) :
    (append j p).cost = 10 * (n + 1) := by
  simp [append, collect, Run.cost, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  ring

def span {n : ℕ} (d a : Fin n → ℕ) : Run ℕ :=
  let terms : Run (Fin n → ℕ) := collect (fun i =>
    ⟨(d i - 1) * a i, [.read, .subtract, .read, .multiply, .write]⟩)
  let total := sum (List.ofFn terms.value)
  ⟨total.value, terms.trace ++ total.trace⟩

theorem span_value {n : ℕ} (d a : Fin n → ℕ) : (span d a).value = boxSpan d a := by
  simp only [span, sum_value, List.sum_ofFn, collect, boxSpan]

theorem span_cost {n : ℕ} (d a : Fin n → ℕ) : (span d a).cost = 8 * n := by
  have hc := collect_cost (fun i : Fin n =>
    (⟨(d i - 1) * a i, [.read, .subtract, .read, .multiply, .write]⟩ : Run ℕ))
  have hs := sum_cost (List.ofFn (fun i : Fin n => (d i - 1) * a i))
  simp only [Run.cost, List.length_ofFn, List.length_cons, List.length_nil,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc hs
  unfold span Run.cost
  rw [List.length_append]
  change _ + (sum (List.ofFn (fun i : Fin n => (d i - 1) * a i))).trace.length = _
  rw [hc, hs]
  omega

def scores {n : ℕ} (d a : Fin n → ℕ) (W : ℕ) : Run (Fin n → ℤ) :=
  collect (fun i => ⟨|((d i * a i : ℕ) : ℤ) - ((W : ℤ) + 1)|,
    [.read, .read, .multiply, .add, .subtract, .compare, .subtract, .write]⟩)

theorem scores_cost {n : ℕ} (d a : Fin n → ℕ) (W : ℕ) :
    (scores d a W).cost = 8 * n := by
  rw [scores, collect_cost]
  simp [Run.cost, Nat.mul_comm]

def minimum : (n : ℕ) → (Fin (n + 1) → ℤ) → Run (Fin (n + 1))
  | 0, _ => ⟨0, [.write]⟩
  | n + 1, f =>
    let old := minimum n (fun i => f i.castSucc)
    ⟨if f (Fin.last (n + 1)) < f old.value.castSucc then Fin.last (n + 1) else old.value.castSucc,
      old.trace ++ [.read, .read, .compare, .write]⟩

theorem minimum_value (n : ℕ) (f : Fin (n + 1) → ℤ) :
    (minimum n f).value = minimumIndex n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [minimum, minimumIndex, ih]

theorem minimum_cost (n : ℕ) (f : Fin (n + 1) → ℤ) : (minimum n f).cost = 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => f i.castSucc)
    simp only [minimum, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def select {n : ℕ} (d a : Fin (n + 1) → ℕ) : Run (Fin (n + 1)) :=
  let W := span d a
  let f := scores d a W.value
  let selected := minimum n f.value
  ⟨selected.value, W.trace ++ f.trace ++ selected.trace⟩

theorem select_value {n : ℕ} (d a : Fin (n + 1) → ℕ) :
    (select d a).value = selectCoordinate d a := by
  simp only [select, minimum_value, span_value]
  rfl

theorem select_cost {n : ℕ} (d a : Fin (n + 1) → ℕ) :
    (select d a).cost ≤ 20 * (n + 1) := by
  have hw := span_cost d a
  have hs := scores_cost d a (span d a).value
  have hm := minimum_cost n (scores d a (span d a).value).value
  simp only [select, Run.cost, List.length_append] at *
  omega

def outsideVector {n : ℕ} (d : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : Run (Fin n → ℕ) :=
  collect (fun i => ⟨d (j.succAbove i), [.compare, .add, .read, .write]⟩)

theorem outsideVector_value {n : ℕ} (d : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    (outsideVector d j).value = outside d j := rfl

theorem outsideVector_cost {n : ℕ} (d : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    (outsideVector d j).cost = 4 * n := by
  rw [outsideVector, collect_cost]
  simp [Run.cost, Nat.mul_comm]

/-- The exact recursive branch rule, with the span and score vectors cached
before scanning and with both permutation directions stored at every step. -/
def ordering : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Run (PermutationTable n)
  | 0, _, _ => identity 0
  | n + 1, d, a =>
    let selected := select d a
    let ds := outsideVector d selected.value
    let as := outsideVector a selected.value
    let W := span ds.value as.value
    let rest := if W.value < 2 * a selected.value then ordering ds.value as.value else identity n
    let out := append selected.value rest.value
    ⟨out.value, selected.trace ++ ds.trace ++ as.trace ++ W.trace ++
      [.read, .multiply, .compare] ++ rest.trace ++ out.trace⟩

theorem ordering_correct {n : ℕ} (d a : Fin n → ℕ) :
    (ordering d a).value.equiv = StabilityOrdering.ordering d a := by
  induction n with
  | zero => exact identity_value 0
  | succ n ih =>
    simp only [ordering, append_value, select_value, outsideVector_value, span_value,
      StabilityOrdering.ordering]
    split_ifs with h
    · rw [ih]
    · rw [identity_value]

/-- The actual word-operation trace is quadratic in the number of input
coordinates; it contains no calls to a defect or representation oracle. -/
theorem ordering_cost {n : ℕ} (d a : Fin n → ℕ) :
    (ordering d a).cost ≤ 100 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [ordering, identity_cost]
  | succ n ih =>
    let selected := select d a
    let ds := outsideVector d selected.value
    let as := outsideVector a selected.value
    let W := span ds.value as.value
    let rest := if W.value < 2 * a selected.value then ordering ds.value as.value else identity n
    have hrest : rest.cost ≤ 100 * (n + 1) ^ 2 := by
      unfold rest
      split_ifs
      · exact ih ds.value as.value
      · rw [identity_cost]
        nlinarith
    have hs := select_cost d a
    have hd := outsideVector_cost d selected.value
    have ha := outsideVector_cost a selected.value
    have hw := span_cost ds.value as.value
    have ho := append_cost selected.value rest.value
    change (select d a).cost ≤ _ at hs
    change ds.cost = _ at hd
    change as.cost = _ at ha
    change W.cost = _ at hw
    have he : (ordering d a).cost = selected.cost + ds.cost + as.cost + W.cost + 3 +
        rest.cost + (append selected.value rest.value).cost := by
      simp only [ordering, Run.cost, List.length_append, List.length_cons, List.length_nil,
        selected, ds, as, W, rest]
    rw [he]
    change selected.cost ≤ _ at hs
    nlinarith

/-- Both stored arrays agree with the original constructive ordering. -/
theorem stored_forward {n : ℕ} (d a : Fin n → ℕ) (i : Fin n) :
    (ordering d a).value.forward[i.val] = StabilityOrdering.ordering d a i := by
  exact congrArg (fun e : Equiv.Perm (Fin n) => e i) (ordering_correct d a)

theorem stored_backward {n : ℕ} (d a : Fin n → ℕ) (i : Fin n) :
    (ordering d a).value.backward[i.val] = (StabilityOrdering.ordering d a).symm i := by
  exact congrArg (fun e : Equiv.Perm (Fin n) => e.symm i) (ordering_correct d a)

theorem ordering_input_cost {n : ℕ} (d a : Fin n → ℕ) :
    (ordering d a).cost ≤ 100 * (MainResourceBounds.inputBits d a + 1) ^ 2 := by
  have hn : n ≤ MainResourceBounds.inputBits d a := by unfold MainResourceBounds.inputBits; omega
  exact (ordering_cost d a).trans (by gcongr)

end PESS.ClassicalOrdering
