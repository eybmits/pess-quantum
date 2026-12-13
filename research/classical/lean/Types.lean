import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
## Counting strings by empirical entropy

Work entirely in natural numbers. With m positions, child word x and fixed
parent word p, the test for an empirical conditional entropy at most u/v is

    monomial p ^ v ≤ 2 ^ (u * m) * monomial (paired p x) ^ v.

Here monomial is the product of c^c over symbol counts c, with 0^0 = 1.
The cardinality bounds are raised to the same positive power v.
-/

namespace PESS.EmpiricalTypes

open Finset
variable {I A P : Type} [Fintype I] [Fintype A] [Fintype P]
  [DecidableEq I] [DecidableEq A] [DecidableEq P]

def hist (x : I → A) (a : A) : ℕ := #{i | x i = a}

def monomial (x : I → A) : ℕ := ∏ a, hist x a ^ hist x a

def paired (p : I → P) (x : I → A) (i : I) := (p i, x i)

omit [DecidableEq I] in
theorem monomial_eq (x : I → A) : monomial x = ∏ i, hist x (x i) := by
  rw [← prod_fiberwise univ x (fun i => hist x (x i))]
  refine prod_congr rfl ?_
  intro a _
  calc
    _ = ∏ _i ∈ univ.filter (fun i => x i = a), hist x a := by
      rw [prod_const]
      rfl
    _ = _ := prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])

omit [DecidableEq I] in
theorem monomial_pos (x : I → A) : 0 < monomial x := by
  rw [monomial_eq]
  exact prod_pos fun i _ => card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

omit [DecidableEq I] [Fintype P] in
theorem marginal (p : I → P) (x : I → A) (b : P) :
    ∑ a, hist (paired p x) (b, a) = hist p b := by
  have h := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun i => p i = b)) univ x
  simpa only [hist, paired, Prod.mk.injEq, filter_filter, mem_univ, and_true, filter_true] using h

/-- Unnormalised conditional product law determined by x, evaluated at y. -/
def weight (p : I → P) (x y : I → A) : ℕ :=
  ∏ i, hist (paired p x) (p i, y i)

theorem weight_sum (p : I → P) (x : I → A) :
    ∑ y : I → A, weight p x y = monomial p := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (a : A) => hist (paired p x) (p i, a)), monomial_eq]
  exact prod_congr rfl (fun i _ => marginal p x (p i))

omit [DecidableEq I] in
/-- All words with the same joint counts have the same weight. -/
theorem weight_eq (p : I → P) (x y : I → A)
    (h : hist (paired p y) = hist (paired p x)) :
    weight p x y = monomial (paired p x) := by
  have he : monomial (paired p y) = monomial (paired p x) := by
    unfold monomial
    rw [h]
  rw [← he, monomial_eq, h]
  rfl

theorem single_type_bound (p : I → P) (x : I → A) (s : Finset (I → A))
    (h : ∀ y ∈ s, hist (paired p y) = hist (paired p x)) :
    s.card * monomial (paired p x) ≤ monomial p := by
  calc
    _ = ∑ _y ∈ s, monomial (paired p x) := by rw [sum_const, smul_eq_mul]
    _ = ∑ y ∈ s, weight p x y := sum_congr rfl (fun y hy => (weight_eq p x y (h y hy)).symm)
    _ ≤ ∑ y : I → A, weight p x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := weight_sum p x

/-- Count by a finite set of codes and a uniform bound on the size of
each fibre. This also applies recursively when the codes are free rows. -/
theorem fibre_power_bound {X T : Type} [DecidableEq T] (s : Finset X)
    (f : X → T) (t : Finset T) (hf : ∀ x ∈ s, f x ∈ t) (v R : ℕ) (hv : 0 < v)
    (h : ∀ b ∈ t, (s.filter (fun x => f x = b)).card ^ v ≤ R) :
    s.card ^ v ≤ t.card ^ v * R := by
  rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
  · rw [hs, card_empty, zero_pow hv.ne']
    exact Nat.zero_le _
  let c (b : T) := (s.filter (fun x => f x = b)).card
  obtain ⟨b, hb, ht⟩ := exists_max_image t c ⟨f x, hf x hx⟩
  have hc : s.card ≤ t.card * c b := by
    calc
      _ = ∑ u ∈ t, c u := by
        unfold c
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hf]
      _ ≤ ∑ _u ∈ t, c b := sum_le_sum ht
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hp := Nat.pow_le_pow_left hc v
  rw [mul_pow] at hp
  exact hp.trans (Nat.mul_le_mul_left _ (h b hb))

/-- Each count is a number from 0 to m inclusive. -/
def profile (x : I → A) (a : A) : Fin (Fintype.card I + 1) :=
  ⟨hist x a, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_univ))⟩

/-- If every word passes the integer conditional entropy test, counting
all possible joint histograms costs at most (m+1)^(|P|⋅|A|). -/
theorem conditional_type_bound (p : I → P) (s : Finset (I → A))
    (v R : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, monomial p ^ v ≤ R * monomial (paired p x) ^ v) :
    s.card ^ v ≤ ((Fintype.card I + 1) ^ (Fintype.card P * Fintype.card A)) ^ v * R := by
  let T := P × A → Fin (Fintype.card I + 1)
  let f (x : I → A) : T := profile (paired p x)
  have hc : Fintype.card T = (Fintype.card I + 1) ^ (Fintype.card P * Fintype.card A) := by
    unfold T
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
  rw [← hc, ← card_univ]
  apply fibre_power_bound s f univ (fun _ _ => mem_univ _) v R hv
  intro t _
  let F := s.filter (fun x => f x = t)
  change F.card ^ v ≤ R
  rcases F.eq_empty_or_nonempty with hF | ⟨x, hx⟩
  · rw [hF, card_empty, zero_pow hv.ne']
    exact Nat.zero_le _
  have hx' := mem_filter.mp hx
  have hh : ∀ y ∈ F, hist (paired p y) = hist (paired p x) := by
    intro y hy
    have e : f y = f x := (mem_filter.mp hy).2.trans hx'.2.symm
    funext a
    exact congrArg Fin.val (congrFun e a)
  have hp := Nat.pow_le_pow_left (single_type_bound p x F hh) v
  rw [mul_pow] at hp
  exact Nat.le_of_mul_le_mul_right (hp.trans (h x hx'.1)) (pow_pos (monomial_pos _) _)

omit [DecidableEq I] in
theorem monomial_unit (x : I → A) :
    monomial (paired (fun _ => ()) x) = monomial x := by
  rw [monomial_eq, monomial_eq]
  simp [hist, paired]

/-- Ordinary empirical types are conditional types with a single parent symbol. -/
theorem type_bound (s : Finset (I → A)) (v R : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, (Fintype.card I ^ Fintype.card I) ^ v ≤ R * monomial x ^ v) :
    s.card ^ v ≤ ((Fintype.card I + 1) ^ Fintype.card A) ^ v * R := by
  have hp : monomial (fun _ : I => ()) = Fintype.card I ^ Fintype.card I := by
    rw [monomial_eq]
    simp [hist]
  have hc : ∀ x ∈ s, monomial (fun _ : I => ()) ^ v ≤
      R * monomial (paired (fun _ => ()) x) ^ v := by
    intro x hx
    rw [hp, monomial_unit]
    exact h x hx
  simpa using conditional_type_bound (fun _ : I => ()) s v R hv hc

omit [DecidableEq I] in
theorem monomial_power (x : I → A) (v : ℕ) :
    monomial x ^ v = ∏ a, hist x a ^ (v * hist x a) := by
  unfold monomial
  rw [← prod_pow]
  exact prod_congr rfl fun a _ => by rw [← pow_mul, Nat.mul_comm]

/-- Exact integer threshold used for the row-pair and four-row lists. -/
theorem entropy_test_bound (s : Finset (I → A)) (u v : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, Fintype.card I ^ (v * Fintype.card I) ≤
      2 ^ (u * Fintype.card I) * ∏ a, hist x a ^ (v * hist x a)) :
    s.card ^ v ≤ ((Fintype.card I + 1) ^ Fintype.card A) ^ v *
      2 ^ (u * Fintype.card I) := by
  apply type_bound s v _ hv
  intro x hx
  rw [← pow_mul, Nat.mul_comm (Fintype.card I), monomial_power]
  exact h x hx

/-- Exact integer conditional threshold used for children of a fixed parent. -/
theorem conditional_entropy_test_bound (p : I → P) (s : Finset (I → A))
    (u v : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, (∏ b, hist p b ^ (v * hist p b)) ≤ 2 ^ (u * Fintype.card I) *
      ∏ ba, hist (paired p x) ba ^ (v * hist (paired p x) ba)) :
    s.card ^ v ≤ ((Fintype.card I + 1) ^ (Fintype.card P * Fintype.card A)) ^ v *
      2 ^ (u * Fintype.card I) := by
  apply conditional_type_bound p s v _ hv
  intro x hx
  rw [monomial_power, monomial_power]
  exact h x hx

section Reconstruction

variable {X J : Type} [Fintype J] [DecidableEq J]

/-- At one reconstruction step the code consists of a family of free
sequences. Each has at most M choices after raising counts to the v-th
power. Use R for the remaining reconstruction steps and R = 1 when the
code already determines the original object. -/
theorem reconstruction_step {Y : Type} [DecidableEq Y] (s : Finset X)
    (code : X → J → Y) (v M R : ℕ) (hv : 0 < v)
    (hseq : ∀ j, (s.image (fun x => code x j)).card ^ v ≤ M)
    (hrest : ∀ b ∈ s.image code, (s.filter (fun x => code x = b)).card ^ v ≤ R) :
    s.card ^ v ≤ M ^ Fintype.card J * R := by
  let choices (j : J) := s.image (fun x => code x j)
  have hc : s.image code ⊆ Fintype.piFinset choices := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨x, hx, rfl⟩
  have hp := Nat.pow_le_pow_left (card_le_card hc) v
  rw [Fintype.card_piFinset, ← prod_pow] at hp
  have h : (s.image code).card ^ v ≤ M ^ Fintype.card J := by
    calc
      _ ≤ ∏ j, (choices j).card ^ v := hp
      _ ≤ ∏ _j : J, M := prod_le_prod (fun j _ => hseq j)
      _ = _ := by rw [prod_const, card_univ]
  exact (fibre_power_bound s code (s.image code) (fun _ hx => mem_image_of_mem _ hx)
    v R hv hrest).trans (Nat.mul_le_mul_right _ h)

/-- At the cut charge one ordinary empirical type bound per free block. -/
theorem cut_bound (s : Finset X) (code : X → J → I → A)
    (u v R : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, ∀ j, (Fintype.card I ^ Fintype.card I) ^ v ≤
      2 ^ (u * Fintype.card I) * monomial (code x j) ^ v)
    (hrest : ∀ b ∈ s.image code, (s.filter (fun x => code x = b)).card ^ v ≤ R) :
    s.card ^ v ≤ (((Fintype.card I + 1) ^ Fintype.card A) ^ v *
      2 ^ (u * Fintype.card I)) ^ Fintype.card J * R := by
  apply reconstruction_step s code v _ R hv _ hrest
  intro j
  apply type_bound _ v _ hv
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact h x hx j

/-- Below a cut each free child is charged conditional on its known
parent. Repeated parent words are allowed, with no independence assumption. -/
theorem descent_bound (s : Finset X) (p : J → I → P) (code : X → J → I → A)
    (u v R : ℕ) (hv : 0 < v)
    (h : ∀ x ∈ s, ∀ j, monomial (p j) ^ v ≤
      2 ^ (u * Fintype.card I) * monomial (paired (p j) (code x j)) ^ v)
    (hrest : ∀ b ∈ s.image code, (s.filter (fun x => code x = b)).card ^ v ≤ R) :
    s.card ^ v ≤ (((Fintype.card I + 1) ^ (Fintype.card P * Fintype.card A)) ^ v *
      2 ^ (u * Fintype.card I)) ^ Fintype.card J * R := by
  apply reconstruction_step s code v _ R hv _ hrest
  intro j
  apply conditional_type_bound (p j) _ v _ hv
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact h x hx j

/-- The final reconstruction step has no residual multiplicity. -/
theorem no_residual_choices {Y : Type} [DecidableEq Y] (s : Finset X)
    (code : X → Y) (v : ℕ) (h : ∀ x ∈ s, ∀ y ∈ s, code x = code y → x = y) (b : Y) :
    (s.filter (fun x => code x = b)).card ^ v ≤ 1 := by
  have h1 : (s.filter (fun x => code x = b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    obtain ⟨hy', he'⟩ := mem_filter.mp hy
    exact h x hx' y hy' (he.trans he'.symm)
  simpa using Nat.pow_le_pow_left h1 v

end Reconstruction

#print axioms single_type_bound
#print axioms entropy_test_bound
#print axioms conditional_entropy_test_bound
#print axioms cut_bound
#print axioms descent_bound
#print axioms no_residual_choices

end PESS.EmpiricalTypes
