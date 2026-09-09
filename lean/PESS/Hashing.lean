import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite, correlated good-bin bound

This file checks the probabilistic intersection step in the proposed PESS
hashing argument. All probabilities are represented by finite counts. The
first and second moment estimates are **explicit hypotheses**, not conclusions
about random primes. No quantum-walk implementation is formalized here.

The variables `y` and `b` are normalized target-value count and bin size:
`y = Y / mu`, `b = B / beta`. If their finite averages satisfy
`average y >= 1`, `average (y^2) <= C`, `average b <= 1`, then at least a
`1 / (8*C)` fraction of outcomes simultaneously have `y >= 1/2` and `b <= 8*C`.
No independence between these two events is required.
-/

namespace PESS

/-- Marginal lower bounds add without independence assumptions. -/
theorem count_first_moment {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (q : Ω → ℝ) (v : Ω → ι → ℝ) (a : ℝ)
    (hsingle : ∀ i ∈ t, a ≤ ∑ o ∈ s, q o * v o i) :
    (t.card : ℝ) * a ≤ ∑ o ∈ s, q o * (∑ i ∈ t, v o i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hsingle

/-- Expanding a count squared turns the second moment into a finite sum of
pair-inclusion probabilities. This identity has no distributional assumptions. -/
theorem weighted_square_sum {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (q : Ω → ℝ) (v : Ω → ι → ℝ) :
    (∑ o ∈ s, q o * (∑ i ∈ t, v o i) ^ 2) =
      ∑ i ∈ t, ∑ j ∈ t, ∑ o ∈ s, q o * v o i * v o j := by
  calc
    _ = ∑ o ∈ s, ∑ i ∈ t, ∑ j ∈ t, q o * v o i * v o j := by
      apply Finset.sum_congr rfl
      intro o ho
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ t, ∑ o ∈ s, ∑ j ∈ t, q o * v o i * v o j := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

/-- Explicit single- and pair-inclusion bounds imply a second-moment bound
for the number of target values hit. The random-prime divisibility estimate
that would supply `hpair` is not proved in this file. -/
theorem binary_count_second_moment {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (q : Ω → ℝ) (v : Ω → ι → ℝ) (A D : ℝ)
    (hv : ∀ o ∈ s, ∀ i ∈ t, v o i = 0 ∨ v o i = 1)
    (hsingle : ∀ i ∈ t, (∑ o ∈ s, q o * v o i) ≤ A)
    (hpair : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      (∑ o ∈ s, q o * v o i * v o j) ≤ D)
    (hD : 0 ≤ D) :
    (∑ o ∈ s, q o * (∑ i ∈ t, v o i) ^ 2) ≤
      (t.card : ℝ) * A + (t.card : ℝ) ^ 2 * D := by
  classical
  rw [weighted_square_sum]
  have hjoint : ∀ i ∈ t, ∀ j ∈ t,
      (∑ o ∈ s, q o * v o i * v o j) ≤ (if i = j then A else 0) + D := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl]
      have hid : (∑ o ∈ s, q o * v o i * v o i) = ∑ o ∈ s, q o * v o i := by
        apply Finset.sum_congr rfl
        intro o ho
        rcases hv o ho i hi with hz | hone
        · simp [hz]
        · simp [hone]
      rw [hid]
      exact (hsingle i hi).trans (le_add_of_nonneg_right hD)
    · simpa only [if_neg hij, zero_add] using hpair i hi j hj hij
  have hsum := Finset.sum_le_sum (fun i hi =>
    Finset.sum_le_sum (fun j hj => hjoint i hi j hj))
  have hcalc : (∑ i ∈ t, ∑ j ∈ t, ((if i = j then A else 0) + D)) =
      (t.card : ℝ) * A + (t.card : ℝ) ^ 2 * D := by
    simp only [Finset.sum_add_distrib]
    have hdiag : (∑ i ∈ t, ∑ j ∈ t, (if i = j then A else 0)) = (t.card : ℝ) * A := by
      simp
    rw [hdiag]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  exact hsum.trans_eq hcalc

/-- The elementary quadratic certificate behind the finite good-bin bound. -/
theorem good_bin_pointwise (y b C : ℝ) (hC : 0 < C) (hb : 0 ≤ b) :
    8 * C * y ≤ 4 * C + 2 * y ^ 2 + C * b +
      8 * C ^ 2 * (if (1 : ℝ) / 2 ≤ y ∧ b ≤ 8 * C then 1 else 0) := by
  by_cases hg : (1 : ℝ) / 2 ≤ y ∧ b ≤ 8 * C
  · simp only [if_pos hg, mul_one]
    have hCb : 0 ≤ C * b := mul_nonneg (le_of_lt hC) hb
    nlinarith [sq_nonneg (y - 2 * C)]
  · simp only [if_neg hg, mul_zero, add_zero]
    by_cases hy : (1 : ℝ) / 2 ≤ y
    · have hbig : 8 * C < b := lt_of_not_ge (fun h => hg ⟨hy, h⟩)
      have hCb : C * (8 * C) ≤ C * b :=
        mul_le_mul_of_nonneg_left (le_of_lt hbig) (le_of_lt hC)
      nlinarith [sq_nonneg (y - 2 * C)]
    · have hsmall : y ≤ (1 : ℝ) / 2 := le_of_lt (lt_of_not_ge hy)
      have hCy : (8 * C) * y ≤ (8 * C) * ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      have hCb : 0 ≤ C * b := mul_nonneg (le_of_lt hC) hb
      nlinarith [sq_nonneg y]

/-- Weighted finite distributions cover, for example, choosing a prime
uniformly and then a residue uniformly modulo that prime. The outcomes need
not have equal probability. The conclusion is a probability lower bound. -/
theorem good_small_bin_probability {α : Type*} (s : Finset α)
    (q y b : α → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hq : ∀ x ∈ s, 0 ≤ q x)
    (htotal : (∑ x ∈ s, q x) = 1)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hfirst : 1 ≤ ∑ x ∈ s, q x * y x)
    (hsecond : (∑ x ∈ s, q x * (y x) ^ 2) ≤ C)
    (hbins : (∑ x ∈ s, q x * b x) ≤ 1) :
    1 ≤ 8 * C * (∑ x ∈ s,
      q x * (if (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C then 1 else 0)) := by
  classical
  have hp := Finset.sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_left (good_bin_pointwise (y x) (b x) C hC (hb x hx))
      (hq x hx))
  have hp' :
      (∑ x ∈ s, 8 * C * (q x * y x)) ≤
      ∑ x ∈ s, (4 * C * q x + 2 * (q x * (y x) ^ 2) + C * (q x * b x) +
        8 * C ^ 2 * (q x *
          (if (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C then 1 else 0))) := by
    convert hp using 1 <;> apply Finset.sum_congr rfl <;> intro x hx <;> ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, mul_one] at hp'
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 8 * C by positivity)
  have hsecond' := mul_le_mul_of_nonneg_left hsecond (show (0 : ℝ) ≤ 2 by norm_num)
  have hbins' := mul_le_mul_of_nonneg_left hbins (le_of_lt hC)
  have hcancel : C * 1 ≤ C * (8 * C * (∑ x ∈ s,
      q x * (if (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C then 1 else 0))) := by
    nlinarith [hp', hfirst', hsecond', hbins']
  exact (mul_le_mul_left hC).mp hcancel

/-- The same probability bound before normalizing the target count and bin
size. This is the form directly usable with hash-family moment estimates. -/
theorem good_small_bin_probability_scaled {α : Type*} (s : Finset α)
    (q Y B : α → ℝ) (C μ β : ℝ)
    (hC : 0 < C) (hμ : 0 < μ) (hβ : 0 < β)
    (hq : ∀ x ∈ s, 0 ≤ q x)
    (htotal : (∑ x ∈ s, q x) = 1)
    (hB : ∀ x ∈ s, 0 ≤ B x)
    (hfirst : μ ≤ ∑ x ∈ s, q x * Y x)
    (hsecond : (∑ x ∈ s, q x * (Y x) ^ 2) ≤ C * μ ^ 2)
    (hbins : (∑ x ∈ s, q x * B x) ≤ β) :
    1 ≤ 8 * C * (∑ x ∈ s,
      q x * (if μ / 2 ≤ Y x ∧ B x ≤ 8 * C * β then 1 else 0)) := by
  classical
  have hb : ∀ x ∈ s, 0 ≤ B x / β := fun x hx => div_nonneg (hB x hx) (le_of_lt hβ)
  have hyfirst : 1 ≤ ∑ x ∈ s, q x * (Y x / μ) := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact (le_div_iff₀ hμ).mpr (by simpa using hfirst)
  have hysecond : (∑ x ∈ s, q x * (Y x / μ) ^ 2) ≤ C := by
    simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hμ)).mpr hsecond
  have hybins : (∑ x ∈ s, q x * (B x / β)) ≤ 1 := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_iff₀ hβ).mpr (by simpa using hbins)
  have hp := good_small_bin_probability s q (fun x => Y x / μ)
    (fun x => B x / β) C hC hq htotal hb hyfirst hysecond hybins
  have hevent : ∀ x, ((1 : ℝ) / 2 ≤ Y x / μ ∧ B x / β ≤ 8 * C) ↔
      (μ / 2 ≤ Y x ∧ B x ≤ 8 * C * β) := by
    intro x
    rw [le_div_iff₀ hμ, div_le_iff₀ hβ]
    ring_nf
  simpa only [hevent] using hp

/-- A deterministic finite version of the second-moment/Markov intersection
argument. In particular, its hypotheses do not assert independence. -/
theorem good_small_bin_count {α : Type*} (s : Finset α) (y b : α → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hfirst : (s.card : ℝ) ≤ ∑ x ∈ s, y x)
    (hsecond : (∑ x ∈ s, (y x) ^ 2) ≤ C * (s.card : ℝ))
    (hbins : (∑ x ∈ s, b x) ≤ (s.card : ℝ)) :
    (s.card : ℝ) ≤ 8 * C *
      ((s.filter fun x => (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C).card : ℝ) := by
  classical
  have hp := Finset.sum_le_sum (fun x hx => good_bin_pointwise (y x) (b x) C hC (hb x hx))
  have hsum :
      8 * C * (∑ x ∈ s, y x) ≤
        4 * C * (s.card : ℝ) + 2 * (∑ x ∈ s, (y x) ^ 2) +
        C * (∑ x ∈ s, b x) + 8 * C ^ 2 *
          ((s.filter fun x => (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C).card : ℝ) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_boole, mul_comm (s.card : ℝ), mul_assoc] using hp
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 8 * C by positivity)
  have hsecond' := mul_le_mul_of_nonneg_left hsecond (show (0 : ℝ) ≤ 2 by norm_num)
  have hbins' := mul_le_mul_of_nonneg_left hbins (le_of_lt hC)
  have hcancel : C * (s.card : ℝ) ≤ C * (8 * C *
      ((s.filter fun x => (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C).card : ℝ)) := by
    nlinarith [hsum, hfirst', hsecond', hbins']
  exact (mul_le_mul_left hC).mp hcancel

/-- A positive sample space contains an outcome that is both rich in target
values and small in total bin size, under the explicit moment hypotheses. -/
theorem exists_good_small_bin {α : Type*} (s : Finset α) (y b : α → ℝ) (C : ℝ)
    (hs : s.Nonempty) (hC : 0 < C)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hfirst : (s.card : ℝ) ≤ ∑ x ∈ s, y x)
    (hsecond : (∑ x ∈ s, (y x) ^ 2) ≤ C * (s.card : ℝ))
    (hbins : (∑ x ∈ s, b x) ≤ (s.card : ℝ)) :
    ∃ x ∈ s, (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C := by
  classical
  have hcount := good_small_bin_count s y b C hC hb hfirst hsecond hbins
  have hspos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hgpos : 0 < (s.filter fun x => (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C).card := by
    by_contra hn
    have hz : (s.filter fun x => (1 : ℝ) / 2 ≤ y x ∧ b x ≤ 8 * C).card = 0 :=
      Nat.eq_zero_of_not_pos hn
    have hnreal : (s.card : ℝ) ≤ 0 := by
      simpa only [hz, Nat.cast_zero, mul_zero] using hcount
    exact (not_le_of_gt hspos) hnreal
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hgpos
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

end PESS
