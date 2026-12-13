import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-!
## A lower bound for the mass of nonzero relations

Each pair of independent uniform masks has probability 1/L², where L=2^m.
The proof counts ordered pairs, including each orientation. We do not assume
that the subset sums are independent or uniformly distributed.

The last six entries of a positive legal list are reserved for the seed.
We count lists with an oversized coordinate and prove a lower bound for
the unfiltered mass under the sixteen-row column law on all remaining lists.
-/

namespace PESS.ClassicalMass
open Finset
noncomputable section
set_option maxHeartbeats 900000

section Counts
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Number of masks with the given integer sum, viewed in the reals. -/
def freq (g : X → ℕ) (v : ℕ) : ℝ :=
  ∑ x, if g x = v then (1:ℝ) else 0

/-- Count of ordered pairs of distinct masks with equal sums. -/
def pairs (g : X → ℕ) : ℝ :=
  ∑ x, ∑ y, if g x = g y ∧ x ≠ y then (1:ℝ) else 0

omit [DecidableEq X] in
theorem weighted (g : X → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    ∑ v ∈ s, freq g v * w v = ∑ x, if g x ∈ s then w (g x) else 0 := by
  simp only [freq, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul, sum_ite_eq]

omit [DecidableEq X] in
theorem total_freq (g : X → ℕ) (s : Finset ℕ) (hg : ∀ x, g x ∈ s) :
    ∑ v ∈ s, freq g v = (Fintype.card X : ℝ) := by
  simpa [hg] using weighted g s (fun _ => 1)

theorem pairs_eq (g : X → ℕ) (s : Finset ℕ) (hg : ∀ x, g x ∈ s) :
    pairs g = (∑ v ∈ s, (freq g v)^2) - Fintype.card X := by
  have h : (∑ v ∈ s, (freq g v)^2) = ∑ x, freq g (g x) := by
    simpa [hg, pow_two] using weighted g s (freq g)
  rw [h, eq_sub_iff_add_eq]
  have hcard : (Fintype.card X:ℝ) = ∑ _ : X, (1:ℝ) := by simp
  rw [hcard, pairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hx : (1:ℝ) = ∑ y, if x = y then (1:ℝ) else 0 := by simp
  conv_lhs => rhs; rw [hx]
  rw [freq, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y; simp
  · simp [hxy, eq_comm (a := g x) (b := g y)]

/-- The same excess profile controls both ordered collisions and Fourier energy. -/
theorem pairs_from_excess (g : X → ℕ) (s : Finset ℕ) (hg : ∀ x, g x ∈ s) :
    pairs g = (∑ v ∈ s, (freq g v - 1)^2) + Fintype.card X - s.card := by
  rw [pairs_eq g s hg]
  simp_rw [sub_sq, mul_one, one_pow, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, total_freq g s hg]
  simp
  ring

end Counts

abbrev Mask (m : ℕ) := Fin m → Bool
variable {m : ℕ}

def population (m : ℕ) : ℕ := 2^m

theorem mask_card (m : ℕ) : Fintype.card (Mask m) = population m := by
  simp [Mask, population]

def key (a : Fin m → ℕ) (x : Mask m) : ℕ :=
  ∑ i, if x i then a i else 0

def signBit (x : Mask m) (i : Fin m) : ℝ := if x i then 1 else -1

/-- Flip a single fair bit without changing the uniform counting measure. -/
private def flip (i : Fin m) : Mask m ≃ Mask m where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem orthogonal (i j : Fin m) :
    ∑ x : Mask m, signBit x i * signBit x j =
      if i = j then (population m : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have hh (x : Mask m) : signBit x i * signBit x i = 1 := by
      unfold signBit; split <;> norm_num
    simp [hh, population]
  rw [ite_eq_right h]
  have anti : (∑ x : Mask m, signBit x i * signBit x j) =
      ∑ x : Mask m, -(signBit x i * signBit x j) := by
    apply Fintype.sum_equiv (flip i)
    intro x
    have same : signBit (flip i x) j = signBit x j := by simp [signBit, flip, Ne.symm h]
    have neg : signBit (flip i x) i = -signBit x i := by
      cases hi : x i <;> simp [signBit, flip, hi]
    rw [same, neg, neg_mul, neg_neg]
  rw [sum_neg_distrib] at anti
  linarith

theorem deviation (a : Fin m → ℕ) (x : Mask m) :
    2 * (key a x : ℝ) - ↑(∑ i, a i) = ∑ i, (a i:ℝ) * signBit x i := by
  unfold key
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hi : x i <;> simp [signBit, hi]; ring

/-- Four times the variance, summed over all masks. -/
theorem second_moment (a : Fin m → ℕ) :
    ∑ x : Mask m, (2 * (key a x : ℝ) - ↑(∑ i, a i))^2 =
      (population m:ℝ) * ∑ i, (a i:ℝ)^2 := by
  simp_rw [deviation, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have ex (j : Fin m) :
      ∑ x : Mask m, (a i:ℝ) * signBit x i * ((a j:ℝ) * signBit x j) =
      (a i:ℝ) * a j * (if i = j then (population m : ℝ) else 0) := by
    rw [← orthogonal, mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [ex, mul_ite, mul_zero]
  simp
  ring

/-- The good-prefix assumptions imply the required second moment estimate. -/
theorem sum_squares_bound (a : Fin m → ℕ)
    (ht : ∑ i, a i ≤ 64 * population m)
    (hm : ∀ i, 1024 * a i ≤ population m) :
    16 * (∑ i, (a i:ℝ)^2) ≤ (population m:ℝ)^2 := by
  have hh : (1024:ℝ) * (∑ i, (a i:ℝ)^2) ≤
      (population m:ℝ) * ↑(∑ i, a i) := by
    rw [Nat.cast_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    have hi : 1024 * (a i:ℝ) ≤ (population m:ℝ) := by exact_mod_cast hm i
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (a i))]
  have hh' : (↑(∑ i, a i):ℝ) ≤ 64 * (population m:ℝ) := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) (population m))]

/-- Integer points at distance at most L/4 from t/2. -/
def window (t L : ℕ) := Icc ((2*t+3-L)/4) ((2*t+L)/4)

theorem window_card (t L : ℕ) : 2 * (window t L).card ≤ L+2 := by
  rw [window, Nat.card_Icc]
  omega

private theorem outside (t L v : ℕ) (h : v ∉ window t L) :
    (L:ℝ)^2 ≤ 4*(2*(v:ℝ) - t)^2 := by
  have hh : 4*v+L < 2*t ∨ 2*t+L < 4*v := by
    rw [window, mem_Icc] at h
    omega
  rcases hh with h₁ | h₂
  · have h' : (4:ℝ)*v+L < 2*t := by exact_mod_cast h₁
    have d : (L:ℝ)^2 ≤ (2*(t:ℝ) - 4*v)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  · have h' : (2:ℝ)*t+L < 4*v := by exact_mod_cast h₂
    have d : (L:ℝ)^2 ≤ (4*(v:ℝ) - 2*t)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith

theorem central_mass (a : Fin m → ℕ)
    (ht : ∑ i, a i ≤ 64 * population m)
    (hm : ∀ i, 1024 * a i ≤ population m) :
    3 * (population m:ℝ) ≤
      4 * (∑ v ∈ window (∑ i, a i) (population m), freq (key a) v) := by
  let L : ℝ := population m
  let s := window (∑ i, a i) (population m)
  have h : (∑ _ : Mask m, L^2) ≤
      (∑ x : Mask m, 4*(2*(key a x:ℝ) - ↑(∑ i, a i))^2) +
      (∑ x : Mask m, if key a x ∈ s then L^2 else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i h
      rw [add_zero]
      exact outside _ _ _ h
  rw [sum_const, card_univ, mask_card, nsmul_eq_mul, ← mul_sum, second_moment,
    ← weighted (key a) s (fun _ => L^2), ← sum_mul] at h
  have sq : 16 * (∑ i, (a i:ℝ)^2) ≤ L^2 := sum_squares_bound a ht hm
  have pos : 0 < L := by unfold L population; positivity
  change 3*L ≤ 4 * ∑ v ∈ s, freq (key a) v
  change L*L^2 ≤ 4*(L*_) + _ at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
  linarith [mul_le_mul_of_nonneg_left sq pos.le]

/-- The sharp constant is unimportant here. At most L/2+1 values carry at
least 3L/4 of the masks, so Cauchy--Schwarz leaves at least L/10 off-diagonal
ordered pairs once L ≥ 88. -/
theorem many_pairs (a : Fin m → ℕ)
    (hl : 88 ≤ population m)
    (ht : ∑ i, a i ≤ 64 * population m)
    (hm : ∀ i, 1024 * a i ≤ population m) :
    (population m : ℝ) ≤ 10 * pairs (key a) := by
  let L := (population m : ℝ)
  let s := window (∑ i, a i) (population m)
  let f := freq (key a)
  let S := range ((∑ i, a i) + 1) ∪ s
  have hg (x : Mask m) : key a x ∈ S := by
    refine mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le ?_))
    apply sum_le_sum
    intro i _
    split <;> simp
  have A : 3*L ≤ 4*(∑ v ∈ s, f v) := central_mass a ht hm
  have B : 2*(s.card:ℝ) ≤ L+2 := by unfold s L; exact_mod_cast window_card (∑ i, a i) (population m)
  have C : (∑ v ∈ s, f v)^2 ≤ (s.card:ℝ) * ∑ v ∈ s, (f v)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  have D : ∑ v ∈ s, (f v)^2 ≤ ∑ v ∈ S, (f v)^2 :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (by intros; positivity)
  have E : 9*L^2 ≤ 8*(L+2)*(∑ v ∈ S, (f v)^2) := by
    have t : 0 ≤ ∑ v ∈ S, (f v)^2 := by positivity
    linarith [pow_le_pow_left₀ (by positivity) A 2,
      mul_le_mul_of_nonneg_left D (Nat.cast_nonneg (α:=ℝ) s.card),
      mul_le_mul_of_nonneg_right B t]
  have F : 88 ≤ L := by unfold L; exact_mod_cast hl
  rw [pairs_eq _ S hg, mask_card]
  change L ≤ 10 * ((∑ v ∈ S, (f v)^2) - L)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*(L+2) by linarith)
  nlinarith [mul_le_mul_of_nonneg_left F (show 0 ≤ L by positivity)]

/-- The signed word from two independent fair masks. -/
def difference (x y : Mask m) (i : Fin m) : ℤ :=
  (if x i then 1 else 0) - (if y i then 1 else 0)

def solves (a : Fin m → ℕ) (d : Fin m → ℤ) : Prop :=
  d ≠ 0 ∧ ∑ i, d i * (a i:ℤ) = 0

theorem difference_ternary (x y : Mask m) (i : Fin m) :
    difference x y i ∈ ({-1,0,1} : Finset ℤ) := by
  cases h : x i <;> cases k : y i <;> norm_num [difference, h, k]

theorem difference_zero (x y : Mask m) : difference x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i
    · rfl
    · norm_num [difference, hx, hy] at hi
    · norm_num [difference, hx, hy] at hi
    · rfl
  · rintro rfl
    funext i
    simp [difference]

theorem difference_sum (x y : Mask m) (a : Fin m → ℕ) :
    (∑ i, difference x y i * (a i:ℤ)) = (key a x:ℤ) - key a y := by
  unfold key
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [difference, hx, hy]

theorem solves_difference (a : Fin m → ℕ) (x y : Mask m) :
    solves a (difference x y) ↔ key a x = key a y ∧ x ≠ y := by
  simp [solves, difference_sum, sub_eq_zero, ne_eq, difference_zero, and_comm]

open Classical in
def solutionMass (a : Fin m → ℕ) : ℝ :=
  (∑ x : Mask m, ∑ y : Mask m,
    if solves a (difference x y) then (1:ℝ) else 0) / (population m:ℝ)^2

theorem mass_eq (a : Fin m → ℕ) :
    solutionMass a = pairs (key a) / (population m:ℝ)^2 := by
  simp only [solutionMass, solves_difference, pairs]

theorem mass_lower (a : Fin m → ℕ)
    (hl : 88 ≤ population m)
    (ht : ∑ i, a i ≤ 64 * population m)
    (hm : ∀ i, 1024 * a i ≤ population m) :
    1 / (10 * (population m:ℝ)) ≤ solutionMass a := by
  have pos : 0 < (population m:ℝ) := by unfold population; positivity
  rw [mass_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (many_pairs a hl ht hm) pos.le]

/-! ### Counting positive ordered lists -/

abbrev Legal (n R : ℕ) :=
  {a : Fin n → ℕ // (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ R}

variable {n R : ℕ}

theorem coord_le (a : Legal n R) (i : Fin n) : a.val i ≤ R :=
  (single_le_sum (f := a.val) (by intros; omega) (mem_univ i)).trans a.property.2

instance legalFinite (n R : ℕ) : Fintype (Legal n R) :=
  Fintype.ofInjective
    (fun a : Legal n R => fun i : Fin n =>
      (⟨a.val i, Nat.lt_succ_of_le (coord_le a i)⟩ : Fin (R+1))) (by
        intro a b h
        exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

private def addHead (x : Legal n R) : Legal (n+1) (R+1) :=
  ⟨Fin.cons 1 x.val, by
    constructor
    · intro i
      cases i using Fin.cases
      · simp
      · simpa using x.property.1 _
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := x.property.2
      omega⟩

private def incHead (x : Legal (n+1) R) : Legal (n+1) (R+1) :=
  ⟨Fin.cons (x.val 0 + 1) (Fin.tail x.val), by
    constructor
    · intro i
      cases i using Fin.cases
      · simp
      · rename_i j
        exact x.property.1 j.succ
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      have h := x.property.2
      rw [Fin.sum_univ_succ] at h
      omega⟩

private theorem legal_split : Function.Bijective
    (Sum.elim addHead incHead : Legal n R ⊕ Legal (n+1) R → Legal (n+1) (R+1)) := by
  constructor
  · intro a b h
    have e := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have t := congrArg Fin.tail e
        simp only [Sum.elim_inl, addHead, Fin.tail_cons] at t
        exact congrArg Sum.inl (Subtype.ext t)
      | inr b =>
        have t := congrFun e 0
        simp only [Sum.elim_inl, Sum.elim_inr, addHead, incHead, Fin.cons_zero] at t
        have := b.property.1 0
        omega
    | inr a =>
      cases b with
      | inl b =>
        have t := congrFun e 0
        simp only [Sum.elim_inl, Sum.elim_inr, addHead, incHead, Fin.cons_zero] at t
        have := a.property.1 0
        omega
      | inr b =>
        apply congrArg Sum.inr
        apply Subtype.ext
        funext i
        have t := congrFun e i
        cases i using Fin.cases <;> simpa [incHead, Fin.tail] using t
  · intro a
    have ha := a.property.2
    rw [Fin.sum_univ_succ] at ha
    by_cases h : a.val 0 = 1
    · refine ⟨Sum.inl ⟨Fin.tail a.val, fun i => a.property.1 i.succ, ?_⟩, ?_⟩
      · simp only [Fin.tail]
        omega
      · apply Subtype.ext
        simp [addHead, ← h]
    · have hp := a.property.1 0
      refine ⟨Sum.inr ⟨Fin.cons (a.val 0 - 1) (Fin.tail a.val), ?_, ?_⟩, ?_⟩
      · intro i
        cases i using Fin.cases
        · simp only [Fin.cons_zero]
          omega
        · rename_i i
          exact a.property.1 i.succ
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        omega
      · apply Subtype.ext
        simp [incHead, Nat.sub_add_cancel hp]

theorem legal_card (n R : ℕ) : Fintype.card (Legal n R) = R.choose n := by
  have empty (r : ℕ) : Fintype.card (Legal 0 r) = 1 := by
    let _ : Unique (Legal 0 r) :=
      ⟨⟨⟨fun _ => 1, by simp⟩⟩, fun _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    exact Fintype.card_unique
  induction R generalizing n with
  | zero =>
    cases n with
    | zero => simp [empty]
    | succ n =>
      rw [Nat.choose_zero_succ]
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun a => (not_lt_of_ge (coord_le a 0)) (a.property.1 0)⟩
  | succ R ih =>
    cases n with
    | zero => simp [empty]
    | succ n =>
      rw [← Fintype.card_congr (Equiv.ofBijective _ legal_split), Fintype.card_sum,
        ih, ih, Nat.choose_succ_succ']

/-- The probability of staying within a reduced budget, in integer form. -/
theorem choose_ratio (A B k u v : ℕ) (hAB : A ≤ B) (h : u*A ≤ v*B) (hv : v ≤ u) :
    u^k * A.choose k ≤ v^k * B.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : u * (A-k) ≤ v * (B-k) := by
      by_cases hk : k ≤ A
      · have hk' := hk.trans hAB
        rw [← Nat.sub_add_cancel hk, ← Nat.sub_add_cancel hk'] at h
        rw [mul_add, mul_add] at h
        exact Nat.le_of_add_le_add_right
          ((Nat.add_le_add_left (Nat.mul_le_mul_right k hv) _).trans h)
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
        omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc, mul_assoc (v^_), Nat.choose_succ_right_eq, Nat.choose_succ_right_eq,
      pow_succ, pow_succ]
    calc
      _ = u^k * A.choose k * (u * (A-k)) := by ring
      _ ≤ v^k * B.choose k * (v * (B-k)) := Nat.mul_le_mul ih step
      _ = _ := by ring

/-- Subtract K at a specified exceptional coordinate. -/
private def trim {K : ℕ} (a : Legal n R) (i : Fin n) (h : K < a.val i) :
    Legal n (R-K) :=
  ⟨fun j => if j = i then a.val i - K else a.val j, by
    constructor
    · intro j
      change 0 < if j = i then a.val i - K else a.val j
      split
      · omega
      · exact a.property.1 j
    · have hsum : (∑ j, if j = i then a.val i - K else a.val j) + K =
          ∑ j, a.val j := by
        have hK : K = ∑ j : Fin n, if j = i then K else 0 := by simp
        conv_lhs => rhs; rw [hK]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases hj : j = i
        · simp [hj, Nat.sub_add_cancel h.le]
        · simp [hj]
      have := a.property.2
      change (∑ j, if j = i then a.val i - K else a.val j) ≤ R-K
      omega⟩

private theorem restore {K : ℕ} (a : Legal n R) (i : Fin n) (h : K < a.val i)
    (j : Fin n) :
    (trim a i h).val j + (if j = i then K else 0) = a.val j := by
  by_cases hj : j = i
  · simp [trim, hj, Nat.sub_add_cancel h.le]
  · simp [trim, hj]

theorem exception_card {K : ℕ} (p : Legal n R → Prop) [DecidablePred p]
    (hp : ∀ a, p a → ∃ i, K < a.val i) :
    Fintype.card {a // p a} ≤ n * (R-K).choose n := by
  let i (x : {a // p a}) := Classical.choose (hp x.val x.property)
  have hi (x : {a // p a}) : K < x.val.val (i x) :=
    Classical.choose_spec (hp x.val x.property)
  let f (x : {a // p a}) : Fin n × Legal n (R-K) := (i x, trim x.val (i x) (hi x))
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    funext j
    have e := congrArg (fun z : Fin n × Legal n (R-K) =>
      z.2.val j + (if j = z.1 then K else 0)) he
    simpa only [f, restore] using e
  simpa only [Fintype.card_prod, Fintype.card_fin, legal_card] using
    Fintype.card_le_of_injective f hf

/-! ### Six reserved inputs -/

def budget (m : ℕ) := 2^(m+6) - 2

theorem budget_eq (m : ℕ) : budget m = 64 * population m - 2 := by
  unfold budget population
  rw [pow_add, mul_comm]
  rfl

def retained (a : Legal (m+6) (budget m)) (i : Fin m) :=
  a.val (Fin.castAdd 6 i)

theorem retained_sum (a : Legal (m+6) (budget m)) :
    ∑ i, retained a i ≤ 64 * population m := by
  have h : (∑ i, retained a i) ≤ ∑ j, a.val j :=
    sum_le_sum_of_injOn (Fin.castAdd 6) (Fin.castAdd_injective m 6).injOn (subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  exact (h.trans a.property.2).trans (by rw [budget_eq]; omega)

def smallMass (a : Legal (m+6) (budget m)) : Prop :=
  solutionMass (retained a) < 1 / (10 * (population m : ℝ))

open Classical in
/-- Uniform ordered legal lists. The fraction with insufficient nonzero solution mass
is at most (m+6)·(65535/65536)^(m+6), with all division cleared. -/
theorem uniform_legal_mass (m : ℕ) (hm : 10 ≤ m) :
    65536^(m+6) * Fintype.card {a : Legal (m+6) (budget m) // smallMass a} ≤
      ((m+6) * 65535^(m+6)) * Fintype.card (Legal (m+6) (budget m)) := by
  classical
  let K := population m / 1024
  have hK : population m = 1024 * K := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [K, population, pow_add]
  have hL : 88 ≤ population m := by
    have pos : 0 < population m := by unfold population; positivity
    omega
  have he : ∀ a : Legal (m+6) (budget m), smallMass a → ∃ i, K < a.val i := by
    intro a ha
    by_contra! h
    apply (not_lt_of_ge (mass_lower (retained a) hL (retained_sum a) _)) ha
    intro i
    unfold retained
    exact (Nat.mul_le_mul_left 1024 (h (Fin.castAdd 6 i))).trans hK.ge
  have hr : 65536 * (budget m - K) ≤ 65535 * budget m := by
    rw [budget_eq]
    omega
  have ratio := choose_ratio (budget m - K) (budget m) (m+6) 65536 65535
    (Nat.sub_le _ _) hr (by decide)
  rw [legal_card]
  calc
    _ ≤ 65536^(m+6) * ((m+6) * (budget m - K).choose (m+6)) :=
      Nat.mul_le_mul_left _ (exception_card smallMass he)
    _ = (m+6) * (65536^(m+6) * (budget m - K).choose (m+6)) := by rw [mul_left_comm]
    _ ≤ _ := by rw [mul_assoc (m+6)]; exact Nat.mul_le_mul_left _ ratio

/-! ### From conditionally sampled columns to pairs of masks -/

section Columns
open Classical

variable {C : Type} [Fintype C]

def fibre (D : C → ℤ) (w : C → ℝ) (d : ℤ) : ℝ :=
  ∑ c, if D c = d then w c else 0

def ternary (d : ℤ) : ℝ :=
  if d = 0 then 1/2 else if d = 1 ∨ d = -1 then 1/4 else 0

def bitDiff (z : Bool × Bool) : ℤ :=
  (if z.1 then 1 else 0) - (if z.2 then 1 else 0)

theorem bitDiff_fibre (d : ℤ) :
    fibre bitDiff (fun _ => 1/4) d = ternary d := by
  by_cases h : d = 0
  · subst d; norm_num [fibre, Fintype.sum_prod_type, Fintype.sum_bool, bitDiff, ternary]
  by_cases h' : d = 1
  · subst d; norm_num [fibre, Fintype.sum_prod_type, Fintype.sum_bool, bitDiff, ternary]
  by_cases h'' : d = -1
  · subst d; norm_num [fibre, Fintype.sum_prod_type, Fintype.sum_bool, bitDiff, ternary]
  norm_num [fibre, Fintype.sum_prod_type, Fintype.sum_bool, bitDiff, ternary,
    h, h', h'', Ne.symm h, Ne.symm h', Ne.symm h'']

def solvedWeight (a : Fin m → ℕ) (D : C → ℤ) (w : C → ℝ) : ℝ :=
  ∑ x : Fin m → C, if solves a (D ∘ x) then ∏ i, w (x i) else 0

/-- Summing over the complete matrix separates across its columns. -/
theorem solvedWeight_fibres (a : Fin m → ℕ) (D : C → ℤ) (w : C → ℝ)
    (s : Finset (Fin m → ℤ)) (hs : ∀ x : Fin m → C, D ∘ x ∈ s) :
    solvedWeight a D w =
      ∑ d ∈ s, if solves a d then ∏ i, fibre D w (d i) else 0 := by
  have hc (d : Fin m → ℤ) : (∏ i, fibre D w (d i)) =
      ∑ x : Fin m → C, if D ∘ x = d then ∏ i, w (x i) else 0 := by
    unfold fibre
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [Fintype.prod_ite_zero]
    by_cases h : D ∘ x = d
    · simp [← h]
    · have h' : ¬ ∀ i, D (x i) = d i := fun hi => h (funext hi)
      simp [h, h']
  simp_rw [hc, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : solves a (D ∘ x)
  · rw [sum_eq_single_of_mem (D ∘ x) (hs x)]
    · simp [h]
    · intro d _ hd
      simp [Ne.symm hd]
  · rw [sum_eq_single_of_mem (D ∘ x) (hs x)]
    · simp [h]
    · intro d _ hd
      simp [Ne.symm hd]

theorem solvedWeight_masks (a : Fin m → ℕ) :
    solvedWeight a bitDiff (fun _ => 1/4) = solutionMass a := by
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
  have r : (∏ _ : Fin m, (1:ℝ) / 4) = 1 / (population m : ℝ)^2 := by
    simp only [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow, population,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  unfold solvedWeight solutionMass
  conv_rhs => rw [← Fintype.sum_prod_type', div_eq_mul_inv, sum_mul]
  apply Fintype.sum_equiv e
  intro x
  have hh : difference (e x).1 (e x).2 = bitDiff ∘ x := rfl
  rw [hh, r]
  split <;> simp [div_eq_mul_inv]

theorem solvedWeight_eq (a : Fin m → ℕ) (D : C → ℤ) (w : C → ℝ)
    (h : ∀ d, fibre D w d = ternary d) :
    solvedWeight a D w = solutionMass a := by
  let s := (univ.image (fun x : Fin m → C => D ∘ x)) ∪
    (univ.image (fun x : Fin m → Bool × Bool => bitDiff ∘ x))
  rw [← solvedWeight_masks, solvedWeight_fibres a D w s
        (fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ x))),
      solvedWeight_fibres a bitDiff _ s
        (fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x)))]
  simp_rw [h, bitDiff_fibre]

/-- Reweight the independent row law by the desired distribution of the total. -/
def mixture (D : C → ℤ) (q : C → ℝ) (x : C) : ℝ :=
  q x * (ternary (D x) / fibre D q (D x))

theorem mixture_fibre (D : C → ℤ) (q : C → ℝ)
    (hq : ∀ d, ternary d ≠ 0 → 0 < fibre D q d) (d : ℤ) :
    fibre D (mixture D q) d = ternary d := by
  calc
    _ = fibre D q d * (ternary d / fibre D q d) := by
      unfold fibre
      rw [sum_mul]
      apply sum_congr rfl
      intro c _
      by_cases h : D c = d
      · simp [mixture, h, fibre]
      · simp [h]
    _ = _ := by
      by_cases h : ternary d = 0
      · simp [h]
      · exact mul_div_cancel₀ _ (hq d h).ne'

abbrev Trit := ↥({-1,0,1} : Finset ℤ)
abbrev Column := Fin 16 → Trit

def total (x : Column) := ∑ i, (x i).val

def base (x : Column) : ℝ :=
  ∏ i, if (x i).val = 0 then (927:ℝ) / 1000 else 73 / 2000

theorem base_pos (x : Column) : 0 < base x := by
  apply prod_pos
  intro i _
  split <;> norm_num

theorem base_fibre (d : ℤ) (h : ternary d ≠ 0) : 0 < fibre total base d := by
  have hd : d ∈ ({-1,0,1} : Finset ℤ) := by
    by_contra he
    simp at he
    simp [ternary, he] at h
  let x : Column := fun i => if i = 0 then ⟨d,hd⟩ else ⟨0, by simp⟩
  have hx : total x = d := by
    unfold total
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [x]
    · intro i _ hi
      simp [x, hi]
  unfold fibre
  apply sum_pos'
  · intro y _
    split
    · exact (base_pos y).le
    · exact le_rfl
  · exact ⟨x, mem_univ _, by simpa [hx] using base_pos x⟩

/-- The actual sixteen-row conditional mixture has exactly the solution mass
of two independent fair masks, before the empirical tests and row caps. -/
theorem sixteen_columns (a : Fin m → ℕ) :
    solvedWeight a total (mixture total base) = solutionMass a :=
  solvedWeight_eq a total _ (mixture_fibre total base base_fibre)

end Columns

open Classical in
/-- The uniform legal input bound expressed directly in terms of the sixteen-row
law. The exceptional set refers to the unfiltered mass of nonzero solutions. -/
theorem uniform_legal_sixteen (m : ℕ) (hm : 10 ≤ m) :
    65536^(m+6) * Fintype.card {a : Legal (m+6) (budget m) //
      solvedWeight (retained a) total (mixture total base) < 1 / (10 * (population m : ℝ))} ≤
      ((m+6) * 65535^(m+6)) * Fintype.card (Legal (m+6) (budget m)) := by
  classical
  have he : (fun a : Legal (m+6) (budget m) =>
      solvedWeight (retained a) total (mixture total base) < 1 / (10 * (population m : ℝ))) =
      smallMass (m := m) := by
    funext a
    simp [sixteen_columns, smallMass]
  have hc := uniform_legal_mass m hm
  rw [← he] at hc
  exact hc

/-! ### Remaining budget for the six reserved coordinates -/

/-- A list with slack less than K is recoverable from that slack and its tail. -/
theorem slack_card (p : Legal (n+1) R → Prop) [DecidablePred p]
    (K : ℕ) (hp : ∀ a, p a → R - (∑ i, a.val i) < K) :
    (R-n) * Fintype.card {a // p a} ≤
      K * (n+1) * Fintype.card (Legal (n+1) R) := by
  let f (x : {a // p a}) : Fin K × Legal n R :=
    (⟨R - (∑ i, x.val.val i), hp _ x.property⟩,
      ⟨Fin.tail x.val.val, fun i => x.val.property.1 i.succ, by
        have h := x.val.property.2
        rw [Fin.sum_univ_succ] at h
        exact (Nat.le_add_left _ _).trans h⟩)
  have hf : Function.Injective f := by
    intro x y he
    have hs : R - (∑ i, x.val.val i) = R - (∑ i, y.val.val i) :=
      congrArg (fun z => z.1.val) he
    have ht : Fin.tail x.val.val = Fin.tail y.val.val :=
      congrArg (fun z => z.2.val) he
    have hx := x.val.property.2
    have hy := y.val.property.2
    have hsum : (∑ i, x.val.val i) = ∑ i, y.val.val i := by omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ y.val.val] at hsum
    have htail : (∑ i : Fin n, x.val.val i.succ) = ∑ i : Fin n, y.val.val i.succ :=
      congrArg (fun v : Fin n → ℕ => ∑ i, v i) ht
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j using Fin.cases
    · omega
    · rename_i j
      exact congrFun ht j
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin, legal_card] at hc
  rw [legal_card]
  calc
    _ ≤ (R-n) * (K * R.choose n) := Nat.mul_le_mul_left _ hc
    _ = K * (R.choose n * (R-n)) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

/-- An upper bound for the fraction of lists whose prefix budget is below K.
For remaining budget at least K, there are at least K.choose 6 completions. -/
theorem small_radius (m K : ℕ) :
    (budget m - (m+5)) *
      Fintype.card {a : Legal (m+6) (budget m) //
        budget m - (∑ i, retained a i) < K} ≤
      K * (m+6) * Fintype.card (Legal (m+6) (budget m)) := by
  apply slack_card (n := m+5)
  intro a ha
  have h : (∑ i, retained a i) ≤ ∑ j, a.val j :=
    sum_le_sum_of_injOn (Fin.castAdd 6) (Fin.castAdd_injective m 6).injOn (subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  exact lt_of_le_of_lt (Nat.sub_le_sub_left h _) ha

#print axioms pairs_from_excess
#print axioms mass_lower
#print axioms uniform_legal_mass
#print axioms sixteen_columns
#print axioms uniform_legal_sixteen
#print axioms small_radius

end
end PESS.ClassicalMass
