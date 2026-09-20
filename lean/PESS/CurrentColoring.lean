import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coloring step in the revised claw restriction

The random experiment is an explicit finite weighted sample space. Its
pairwise joint law is a displayed hypothesis. All first-moment, pointwise
maximum and good-coloring bounds are derived from the actual color counts.
This does not construct an efficient pairwise-independent hash family,
formalize cubic-polynomial sampling, or implement quantum claw search.
-/

open scoped BigOperators
namespace PESS.CurrentColoring

noncomputable def zeroCount {h : ℕ} (c : Fin h → Bool) : ℝ :=
  ∑ i, if c i = false then 1 else 0

noncomputable def oneCount {h : ℕ} (c : Fin h → Bool) : ℝ :=
  ∑ i, if c i = true then 1 else 0

/-- Each edge is oriented from a zero-colored position to a one-colored one.
The product counts each undirected cross-color edge once. -/
noncomputable def edgeCount {K h : ℕ} (c : Fin K → Fin h → Bool) : ℝ :=
  ∑ k, zeroCount (c k) * oneCount (c k)

theorem counts_partition {h : ℕ} (c : Fin h → Bool) :
    zeroCount c + oneCount c = h := by
  unfold zeroCount oneCount
  rw [← Finset.sum_add_distrib]
  have hi (i : Fin h) :
      (if c i = false then (1 : ℝ) else 0) +
      (if c i = true then (1 : ℝ) else 0) = 1 := by
    cases hc : c i <;> simp [hc]
  simp_rw [hi]
  simp

theorem counts_nonnegative {h : ℕ} (c : Fin h → Bool) :
    0 ≤ zeroCount c ∧ 0 ≤ oneCount c := by
  constructor <;> simp only [zeroCount, oneCount] <;>
    apply Finset.sum_nonneg <;> intros <;> positivity

theorem edgeCount_nonnegative {K h : ℕ} (c : Fin K → Fin h → Bool) :
    0 ≤ edgeCount c := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (counts_nonnegative (c k)).1 (counts_nonnegative (c k)).2

theorem edgeCount_upper {K h : ℕ} (c : Fin K → Fin h → Bool) :
    edgeCount c ≤ (K : ℝ) * h ^ 2 / 4 := by
  have hk (k : Fin K) : zeroCount (c k) * oneCount (c k) ≤ (h : ℝ)^2/4 := by
    have hp := counts_partition (c k)
    nlinarith [sq_nonneg (zeroCount (c k) - oneCount (c k))]
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
  simpa [edgeCount, mul_div_assoc] using hs

theorem edgeCount_as_pairs {K h : ℕ} (c : Fin K → Fin h → Bool) :
    edgeCount c = ∑ k, ∑ i, ∑ j,
      if c k i = false ∧ c k j = true then (1 : ℝ) else 0 := by
  unfold edgeCount zeroCount oneCount
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases hi : c k i <;> cases hj : c k j <;> simp [hi, hj]

/-- Only the cross-color part of the pairwise-unbiased law is needed.
No independence across groups or across all positions is assumed. -/
theorem edgeCount_expectation {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    {K h : ℕ} (c : Ω → Fin K → Fin h → Bool)
    (hpair : ∀ k i j, i ≠ j →
      (∑ x ∈ s, q x *
        (if c x k i = false ∧ c x k j = true then (1 : ℝ) else 0)) = 1/4) :
    (∑ x ∈ s, q x * edgeCount (c x)) =
      (K : ℝ) * h * (h - 1) / 4 := by
  classical
  simp_rw [edgeCount_as_pairs, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hp (k : Fin K) (i j : Fin h) :
      (∑ x ∈ s, q x *
        (if c x k i = false ∧ c x k j = true then (1 : ℝ) else 0)) =
      if i = j then 0 else 1/4 := by
    by_cases hij : i = j
    · subst j
      have hc (x : Ω) : ¬(c x k i = false ∧ c x k i = true) := by
        cases hci : c x k i <;> simp [hci]
      simp [hc]
    · rw [if_neg hij]
      exact hpair k i j hij
  have sum_offdiag (i : Fin h) :
      (∑ j : Fin h, if i = j then (0 : ℝ) else 1/4) = (h : ℝ)/4 - 1/4 := by
    have ht (j : Fin h) : (if i = j then (0 : ℝ) else 1/4) =
        1/4 - (if i = j then 1/4 else 0) := by
      split_ifs <;> norm_num
    simp_rw [ht, Finset.sum_sub_distrib]
    simp
    ring
  have inner (k : Fin K) :
      (∑ x ∈ s, ∑ i : Fin h, ∑ j : Fin h,
        q x * (if c x k i = false ∧ c x k j = true then (1 : ℝ) else 0)) =
      (h : ℝ) * (h - 1) / 4 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : Fin h, ∑ j : Fin h,
          if i = j then (0 : ℝ) else 1/4 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact hp k i j
      _ = (h : ℝ) * (h / 4 - 1/4) := by simp_rw [sum_offdiag]; simp; ring
      _ = _ := by ring
  simp_rw [inner]
  simp
  ring

/-- A bounded finite random variable with mean at least half its maximum
exceeds one quarter of that maximum with probability at least one third. -/
theorem finite_quarter_tail {Ω : Type*} (s : Finset Ω) (q X : Ω → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hq : ∀ x ∈ s, 0 ≤ q x) (htotal : (∑ x ∈ s, q x) = 1)
    (hupper : ∀ x ∈ s, X x ≤ M)
    (hmean : M/2 ≤ ∑ x ∈ s, q x * X x) :
    1/3 ≤ ∑ x ∈ s, q x * (if M/4 ≤ X x then (1 : ℝ) else 0) := by
  classical
  have hp (x : Ω) (hx : x ∈ s) :
      X x ≤ M/4 + 3*M/4 * (if M/4 ≤ X x then (1 : ℝ) else 0) := by
    split_ifs with hg
    · have := hupper x hx
      linarith
    · have := le_of_lt (lt_of_not_ge hg)
      linarith
  have hs := Finset.sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_left (hp x hx) (hq x hx))
  have heq : (∑ x ∈ s, q x *
      (M/4 + 3*M/4 * (if M/4 ≤ X x then (1 : ℝ) else 0))) =
      M/4 + 3*M/4 * (∑ x ∈ s, q x *
        (if M/4 ≤ X x then (1 : ℝ) else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, htotal]
    have hh : (∑ x ∈ s, q x * (3*M/4 * (if M/4 ≤ X x then (1 : ℝ) else 0))) =
        3*M/4 * (∑ x ∈ s, q x * (if M/4 ≤ X x then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hh]
    ring
  rw [heq] at hs
  nlinarith

/-- The manuscript's good-coloring probability, for any finite distribution
with the displayed pairwise-unbiased joint law. Efficient generation of that
law is not proved or assigned zero cost here. -/
theorem good_coloring_probability {Ω : Type*} (s : Finset Ω) (q : Ω → ℝ)
    {K h : ℕ} (c : Ω → Fin K → Fin h → Bool)
    (hK : 1 ≤ K) (hh : 2 ≤ h)
    (hq : ∀ x ∈ s, 0 ≤ q x) (htotal : (∑ x ∈ s, q x) = 1)
    (hpair : ∀ k i j, i ≠ j →
      (∑ x ∈ s, q x *
        (if c x k i = false ∧ c x k j = true then (1 : ℝ) else 0)) = 1/4) :
    1/3 ≤ ∑ x ∈ s, q x *
      (if (K : ℝ) * h^2 / 16 ≤ edgeCount (c x) then (1 : ℝ) else 0) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hhr : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hm : 0 < (K : ℝ) * h^2 / 4 := by positivity
  have hmean : ((K : ℝ) * h^2/4)/2 ≤ ∑ x ∈ s, q x * edgeCount (c x) := by
    rw [edgeCount_expectation s q c hpair]
    have hhm2 : (0 : ℝ) ≤ (h : ℝ) - 2 := by linarith
    have hp : (0 : ℝ) ≤ (K : ℝ) * h * (h - 2) :=
      mul_nonneg (by positivity) hhm2
    nlinarith
  have ht := finite_quarter_tail s q (fun x => edgeCount (c x))
    ((K : ℝ)*h^2/4) hm hq htotal (fun x _ => edgeCount_upper (c x)) hmean
  have he : ((K : ℝ)*h^2/4)/4 = (K : ℝ)*h^2/16 := by ring
  simpa only [he] using ht

end PESS.CurrentColoring
