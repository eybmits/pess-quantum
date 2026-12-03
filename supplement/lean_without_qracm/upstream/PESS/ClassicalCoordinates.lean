module

public import PESS.MixedRadix
public import PESS.CompactRightRank
public import PESS.MainResourceBounds
public import PESS.StabilityReductions

@[expose] public section

/-!
# Executed classical coordinate maps

Measured binary ranks are decoded by explicit products, integer quotient and
remainder. The trace records the reads, arithmetic, comparisons and writes
performed by these routines. Correctness identifies their actual values
with the mixed-radix maps used in the output law, so those maps need not be
charged as free relabelings.
-/

namespace PESS.ClassicalCoordinates

open scoped BigOperators
open CarryCore KernelStructure MainResourceBounds CompactBoxSplit

set_option maxHeartbeats 1000000

inductive Operation
  | read | write | add | subtract | multiply | divide | remainder | compare
  deriving DecidableEq

structure Run (A : Type*) where
  value : A
  trace : List Operation

def Run.cost {A : Type*} (r : Run A) : ℕ := r.trace.length

/-- A fixed-length classical vector loop; each coordinate routine supplies
its own literal primitive-operation trace. -/
def collect {m : ℕ} {A : Type*} (f : Fin m → Run A) : Run (Fin m → A) :=
  ⟨fun i => (f i).value, (List.ofFn (fun i => (f i).trace)).flatten⟩

theorem collect_cost {m : ℕ} {A : Type*} (f : Fin m → Run A) :
    (collect f).cost = ∑ i, (f i).cost := by
  simp [collect, Run.cost, List.length_flatten, List.map_ofFn, List.sum_ofFn]

theorem collect_cost_le {m : ℕ} {A : Type*} (f : Fin m → Run A) (K : ℕ)
    (h : ∀i, (f i).cost ≤ K) : (collect f).cost ≤ m * K := by
  rw [collect_cost]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

/-- Read a radix, multiply the running product, and write it back. -/
def product : List ℕ → Run ℕ
  | [] => ⟨1, []⟩
  | x :: xs =>
    let r := product xs
    ⟨x * r.value, [.read] ++ r.trace ++ [.multiply, .write]⟩

theorem product_value (xs : List ℕ) : (product xs).value = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [product, List.prod_cons, ih]

theorem product_cost (xs : List ℕ) : (product xs).cost = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [product, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

def sum : List ℕ → Run ℕ
  | [] => ⟨0, []⟩
  | x :: xs =>
    let r := sum xs
    ⟨x + r.value, [.read] ++ r.trace ++ [.add, .write]⟩

theorem sum_value (xs : List ℕ) : (sum xs).value = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum, List.sum_cons, ih]

theorem sum_cost (xs : List ℕ) : (sum xs).cost = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sum, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
    omega

variable {m : ℕ}

/-- Prefix places are computed from the input radices, not supplied as a
free rank-decoding oracle. -/
def prefixProduct (d : Fin m → ℕ) (i : Fin m) : Run ℕ :=
  product (List.ofFn (fun j : Fin i.val => d (Fin.castLE i.isLt.le j)))

theorem prefix_value (d : Fin m → ℕ) (i : Fin m) :
    (prefixProduct d i).value = place d i := by
  rw [prefixProduct, product_value, List.prod_ofFn, MixedRadix.prefix_product]
  rfl

theorem prefix_cost (d : Fin m → ℕ) (i : Fin m) : (prefixProduct d i).cost = 3 * i.val := by
  rw [prefixProduct, product_cost, List.length_ofFn]

def digit (d : Fin m → ℕ) (rank : ℕ) (i : Fin m) : Run ℕ :=
  let P := prefixProduct d i
  ⟨rank / P.value % d i, P.trace ++ [.read, .divide, .read, .remainder, .write]⟩

theorem digit_value (d : Fin m → ℕ) (rank : ℕ) (i : Fin m) :
    (digit d rank i).value = rank / place d i % d i := by
  simp only [digit, prefix_value]

theorem digit_cost (d : Fin m → ℕ) (rank : ℕ) (i : Fin m) :
    (digit d rank i).cost = 3 * i.val + 5 := by
  have h := prefix_cost d i
  simp only [digit, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def unrank (d : Fin m → ℕ) (rank : ℕ) : Run (Fin m → ℕ) := collect (digit d rank)

/-- Exact execution of the previously used finite mixed-radix inverse. -/
theorem unrank_correct (d : Fin m → ℕ) (rank : Fin (∏ i, d i)) :
    (unrank d rank.val).value = ((MixedRadix.rankEquiv d).symm rank).val := by
  funext i
  rw [show (unrank d rank.val).value i = (digit d rank.val i).value by rfl, digit_value]
  change rank.val / place d i % d i =
    rank.val / (∏ j : Fin i.val, d (Fin.castLE i.isLt.le j)) % d i
  rw [MixedRadix.prefix_product]
  rfl

theorem unrank_cost (d : Fin m → ℕ) (rank : ℕ) :
    (unrank d rank).cost ≤ m * (3 * m + 5) := by
  apply collect_cost_le
  intro i
  rw [digit_cost]
  have := i.isLt
  omega

def rankTerm (d x : Fin m → ℕ) (i : Fin m) : Run ℕ :=
  let P := prefixProduct d i
  ⟨P.value * x i, P.trace ++ [.read, .multiply, .write]⟩

theorem rankTerm_value (d x : Fin m → ℕ) (i : Fin m) :
    (rankTerm d x i).value = place d i * x i := by simp only [rankTerm, prefix_value]

theorem rankTerm_cost (d x : Fin m → ℕ) (i : Fin m) :
    (rankTerm d x i).cost = 3 * i.val + 3 := by
  have h := prefix_cost d i
  simp only [rankTerm, Run.cost, List.length_append, List.length_cons, List.length_nil] at *
  omega

def rank (d x : Fin m → ℕ) : Run ℕ :=
  let terms := collect (rankTerm d x)
  let total := sum (List.ofFn terms.value)
  ⟨total.value, terms.trace ++ total.trace⟩

theorem rank_value (d x : Fin m → ℕ) : (rank d x).value = ∑ i, place d i * x i := by
  simp only [rank, sum_value, List.sum_ofFn, collect, rankTerm_value]

/-- The forward rank is also computed by the counted program. -/
theorem rank_correct (d : Fin m → ℕ) (x : DigitBox d) :
    (rank d x.val).value = (MixedRadix.rankEquiv d x).val := by
  rw [rank_value]
  change (∑ i, place d i * x.val i) = (finPiFinEquiv (MixedRadix.digitEquiv d x)).val
  rw [finPiFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [MixedRadix.prefix_product]
  simp only [MixedRadix.digitEquiv, Equiv.coe_fn_mk, place]
  exact Nat.mul_comm _ _

theorem rank_cost (d x : Fin m → ℕ) : (rank d x).cost ≤ m * (3 * m + 6) := by
  have ht : (collect (rankTerm d x)).cost ≤ m * (3 * m + 3) := by
    apply collect_cost_le
    intro i
    rw [rankTerm_cost]
    have := i.isLt
    omega
  have hs := sum_cost (List.ofFn (collect (rankTerm d x)).value)
  simp only [List.length_ofFn] at hs
  unfold rank Run.cost
  rw [List.length_append]
  change _ + _ ≤ _
  change (collect (rankTerm d x)).trace.length ≤ _ at ht
  change (sum (List.ofFn (collect (rankTerm d x)).value)).trace.length = _ at hs
  nlinarith

theorem coordinate_cost_polynomial (d x : Fin m → ℕ) (r : ℕ) :
    (rank d x).cost ≤ 10 * (m + 1) ^ 2 ∧ (unrank d r).cost ≤ 10 * (m + 1) ^ 2 := by
  have hr := rank_cost d x
  have hu := unrank_cost d r
  constructor <;> nlinarith

/-- The actual compact search-coordinate decoder is this same program. -/
theorem compact_unrank_correct (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (r : Fin (Fintype.card (Right d i h))) :
    (unrank (rightRadix d i h) r.val).value = ((CompactRightRank.rank d i h).symm r).val := by
  funext j
  change (digit (rightRadix d i h) r.val j).value = _
  rw [digit_value, CompactRightRank.rank_symm_digit]
  rfl

/-- Every prefixProduct and radix fits a word of size `digitBits+1`; quotient and
remainder decrease the decoded rank and therefore fit the same word. -/
theorem coordinate_operands (d : Fin m → ℕ) (hd : ∀i, 1 ≤ d i)
    (r : Fin (∏ i, d i)) (i : Fin m) :
    place d i < 2 ^ (digitBits d + 1) ∧ d i < 2 ^ (digitBits d + 1) ∧
    r.val < 2 ^ (digitBits d + 1) ∧
    r.val / place d i < 2 ^ (digitBits d + 1) ∧
    (digit d r.val i).value < 2 ^ (digitBits d + 1) := by
  have hN := population_le_pow_digitBits d
  have hpow : (∏ i, d i) < 2 ^ (digitBits d + 1) := by
    change (∏ i, d i) ≤ 2 ^ digitBits d at hN
    rw [pow_succ]
    have hp : 0 < 2 ^ digitBits d := by positivity
    omega
  have hpref : place d i ≤ ∏ j, d j := Finset.prod_le_univ_prod_of_one_le hd
  have hrad : d i ≤ ∏ j, d j := by
    simpa using (Finset.prod_le_univ_prod_of_one_le (s := {i}) hd)
  have hr := r.isLt.trans hpow
  have hdiv := (Nat.div_le_self r.val (place d i)).trans_lt hr
  refine ⟨hpref.trans_lt hpow, hrad.trans_lt hpow, hr, hdiv, ?_⟩
  rw [digit_value]
  exact (Nat.mod_lt _ (by have := hd i; omega)).trans (hrad.trans_lt hpow)

end PESS.ClassicalCoordinates
