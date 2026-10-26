module
public import PESS.DenseBin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field

public section

/-!
# Joint hash-bin moments

The hash distribution may be arbitrary. The sole hashing assumption is
an explicit upper bound on the probability that two distinct keys
receive the same label. This file proves the moment inputs used by
`PESS.DenseBin.good_bin_mass_from_moments`.
-/

namespace PESS.HashMoments

open scoped BigOperators
open PESS.DenseBin

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Ω V T : Type*} [Fintype Ω] [Fintype V] [Fintype T]

@[expose] def bin (h : V → T) (w : V → ℝ) (t : T) : ℝ := by
  classical
  exact ∑ v, if h v = t then w v else 0

omit [Fintype T] in
theorem bin_nonneg (h : V → T) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : T) :
    0 ≤ bin h w t := by
  classical
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> simp_all

theorem sum_bins (h : V → T) (w : V → ℝ) :
    ∑ t, bin h w t = ∑ v, w v := by
  classical
  unfold bin
  rw [Finset.sum_comm]
  simp

theorem sum_bin_squares (h : V → T) (w : V → ℝ) :
    ∑ t, (bin h w t) ^ 2 =
      ∑ u, ∑ v, if h u = h v then w u * w v else 0 := by
  classical
  simp only [bin, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [mul_ite, eq_comm, mul_comm]

theorem expect_sum (p : Law Ω) (f : V → Ω → ℝ) :
    p.expect (fun ω => ∑ v, f v ω) = ∑ v, p.expect (f v) := by
  unfold Law.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_indicator (p : Law Ω) (E : Ω → Prop) (c : ℝ) :
    p.expect (fun ω => if E ω then c else 0) = c * p.mass E := by
  classical
  simp only [Law.mass, Law.restricted]
  rw [← p.expect_mul_const]
  congr 1
  funext ω
  split_ifs <;> simp_all

theorem expected_square_identity (p : Law Ω) (h : Ω → V → T) (w : V → ℝ) :
    p.expect (fun ω => ∑ t, (bin (h ω) w t) ^ 2) =
      ∑ u, ∑ v, (w u * w v) * p.mass (fun ω => h ω u = h ω v) := by
  classical
  simp_rw [sum_bin_squares]
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact expect_indicator p (fun ω => h ω u = h ω v) (w u * w v)

/-- The standard second-moment estimate for pairwise collision-bounded hashing. -/
theorem expected_square_le (p : Law Ω) (h : Ω → V → T) (w : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hη : 0 ≤ η)
    (hpair : ∀ u v, u ≠ v → p.mass (fun ω => h ω u = h ω v) ≤ η) :
    p.expect (fun ω => ∑ t, (bin (h ω) w t) ^ 2) ≤
      (∑ v, (w v) ^ 2) + η * (∑ v, w v) ^ 2 := by
  classical
  rw [expected_square_identity]
  have hpone : p.mass (fun _ : Ω => True) = 1 := by
    simp [Law.mass, Law.restricted, Law.expect, p.weight_sum]
  calc
    (∑ u, ∑ v, (w u * w v) * p.mass (fun ω => h ω u = h ω v)) ≤
        ∑ u, ∑ v, ((if u = v then (w u) ^ 2 else 0) + η * (w u * w v)) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases heq : u = v
      · subst v
        simp only [ite_true, hpone, mul_one]
        nlinarith [mul_nonneg hη (sq_nonneg (w u))]
      · have hc := mul_le_mul_of_nonneg_left (hpair u v heq) (mul_nonneg (hw u) (hw v))
        simpa [heq, mul_comm] using hc
    _ = (∑ v, (w v) ^ 2) + η * (∑ v, w v) ^ 2 := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

variable [Nonempty T]

/-- Append an independent uniform label to an arbitrary finite hash law. -/
@[expose] def withUniformLabel (p : Law Ω) : Law (Ω × T) where
  weight z := p.weight z.1 / (Fintype.card T : ℝ)
  weight_nonneg z := div_nonneg (p.weight_nonneg z.1) (Nat.cast_nonneg _)
  weight_sum := by
    have hcard : (Fintype.card T : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [mul_div_cancel₀ _ hcard]
    exact p.weight_sum

theorem expect_uniform_label (p : Law Ω) (f : Ω → T → ℝ) :
    (withUniformLabel (T := T) p).expect (fun z => f z.1 z.2) =
      p.expect (fun ω => ∑ t, f ω t) / (Fintype.card T : ℝ) := by
  simp only [Law.expect, withUniformLabel, Fintype.sum_prod_type]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum]

theorem joint_first_moment (p : Law Ω) (h : Ω → V → T) (w : V → ℝ) :
    (withUniformLabel (T := T) p).expect (fun z => bin (h z.1) w z.2) =
      (∑ v, w v) / (Fintype.card T : ℝ) := by
  rw [expect_uniform_label p (fun ω t => bin (h ω) w t)]
  simp_rw [sum_bins]
  rw [p.expect_const]

theorem joint_second_moment_le (p : Law Ω) (h : Ω → V → T) (w : V → ℝ) (η : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hη : 0 ≤ η)
    (hpair : ∀ u v, u ≠ v → p.mass (fun ω => h ω u = h ω v) ≤ η) :
    (withUniformLabel (T := T) p).expect (fun z => (bin (h z.1) w z.2) ^ 2) ≤
      ((∑ v, (w v) ^ 2) + η * (∑ v, w v) ^ 2) / (Fintype.card T : ℝ) := by
  rw [expect_uniform_label p (fun ω t => (bin (h ω) w t) ^ 2)]
  exact div_le_div_of_nonneg_right (expected_square_le p h w η hw hη hpair) (Nat.cast_nonneg _)

/-- Specialization to the diagonal and pairwise bounds used in Lemma 5. -/
theorem joint_dense_moment (p : Law Ω) (h : Ω → V → T) (w : V → ℝ) (S : ℝ)
    (hS : 0 < S) (hw : ∀ v, 0 ≤ w v)
    (hpair : ∀ u v, u ≠ v → p.mass (fun ω => h ω u = h ω v) ≤ 1 / S)
    (hdiag : (∑ v, (w v) ^ 2) ≤ (∑ v, w v) ^ 2 / S) :
    (withUniformLabel (T := T) p).expect (fun z => (bin (h z.1) w z.2) ^ 2) ≤
      2 * (∑ v, w v) ^ 2 / (S * (Fintype.card T : ℝ)) := by
  have hm := joint_second_moment_le p h w (1 / S) hw (by positivity) hpair
  calc
    _ ≤ ((∑ v, (w v) ^ 2) + (1 / S) * (∑ v, w v) ^ 2) / (Fintype.card T : ℝ) := hm
    _ ≤ ((∑ v, w v) ^ 2 / S + (1 / S) * (∑ v, w v) ^ 2) / (Fintype.card T : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add hdiag (le_refl _)) (Nat.cast_nonneg _)
    _ = _ := by ring

/--
Composition with the good-bin theorem. `n` counts inputs in each key
fiber and `w` counts its excess. Their connection to an actual input
map is separate from this generic finite-hashing statement.
-/
theorem good_bin_mass_of_hashing (p : Law Ω) (h : Ω → V → T)
    (n w : V → ℝ) (S Δ : ℝ)
    (hn : ∀ v, 0 ≤ n v) (hw : ∀ v, 0 ≤ w v)
    (hM : 0 < ∑ v, n v) (hF : 0 < ∑ v, w v) (hS : 0 < S)
    (hΔ0 : 0 ≤ Δ) (hΔF : Δ ≤ ∑ v, w v)
    (hpair : ∀ u v, u ≠ v → p.mass (fun ω => h ω u = h ω v) ≤ 1 / S)
    (hdiag : (∑ v, (w v) ^ 2) ≤ (∑ v, w v) ^ 2 / S) :
    S / (8 * (Fintype.card T : ℝ)) ≤
      (withUniformLabel (T := T) p).mass (fun z =>
        bin (h z.1) n z.2 ≤ 32 * (∑ v, n v) / S ∧
        Δ / (4 * (Fintype.card T : ℝ)) ≤ bin (h z.1) w z.2) := by
  apply good_bin_mass_from_moments
    (withUniformLabel (T := T) p)
    (fun z => bin (h z.1) n z.2)
    (fun z => bin (h z.1) w z.2)
    (∑ v, w v) (∑ v, n v) S (Fintype.card T : ℝ) Δ
    hF hM hS
  · exact_mod_cast Fintype.card_pos
  · exact hΔ0
  · exact hΔF
  · intro z
    exact bin_nonneg (h z.1) n hn z.2
  · intro z
    exact bin_nonneg (h z.1) w hw z.2
  · exact joint_first_moment p h w
  · exact joint_dense_moment p h w S hS hw hpair hdiag
  · exact (joint_first_moment p h n).le

end

end PESS.HashMoments
