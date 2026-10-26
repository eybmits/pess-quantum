module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The probabilistic core of the dense-excess lemma

This file proves the weighted truncation argument in Steps 2--3 of
Lemma 5 of `PESS_STOC_Expanded.tex`. Its inputs are the first and second
moments on a *joint* finite prime--label probability space. It does not
assume independence of bin size and excess.

The moment derivation, integer prime-bin construction, quantum search,
exact unranking, and modular padding are separate obligations. No claim
of a complete algorithm formalization is made by this module.
-/

namespace PESS.DenseBin

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- A finite probability law, represented by nonnegative real weights. -/
structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1

namespace Law

def expect (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ i, p.weight i * f i

def restricted (p : Law Ω) (f : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact p.expect (fun i => if E i then f i else 0)

def mass (p : Law Ω) (E : Ω → Prop) : ℝ := p.restricted (fun _ => 1) E

theorem expect_nonneg (p : Law Ω) {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ p.expect f := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.weight_nonneg i) (hf i))

theorem expect_mono (p : Law Ω) {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    p.expect f ≤ p.expect g := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.weight_nonneg i))

theorem expect_add (p : Law Ω) (f g : Ω → ℝ) :
    p.expect (fun i => f i + g i) = p.expect f + p.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const (p : Law Ω) (c : ℝ) :
    p.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, p.weight_sum]

theorem expect_mul_const (p : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    p.expect (fun i => c * f i) = c * p.expect f := by
  simp [expect, Finset.mul_sum, mul_assoc, mul_comm]

theorem restricted_nonneg (p : Law Ω) {f : Ω → ℝ} (hf : ∀ i, 0 ≤ f i)
    (E : Ω → Prop) : 0 ≤ p.restricted f E := by
  classical
  apply p.expect_nonneg
  intro i
  split_ifs <;> simp_all

theorem mass_nonneg (p : Law Ω) (E : Ω → Prop) : 0 ≤ p.mass E := by
  apply p.restricted_nonneg
  intro i
  norm_num

/-- Cauchy--Schwarz for the mass of a restricted random variable. -/
theorem restricted_sq_le (p : Law Ω) (f : Ω → ℝ) (E : Ω → Prop) :
    (p.restricted f E) ^ 2 ≤ p.expect (fun i => (f i) ^ 2) * p.mass E := by
  classical
  simp only [restricted, expect, mass]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (p.weight_nonneg i) (sq_nonneg (f i))
  · intro i _
    split_ifs <;> simp_all [p.weight_nonneg]
  · intro i _
    split_ifs <;> nlinarith [p.weight_nonneg i]

/-- Markov's inequality in a form that avoids division by the threshold. -/
theorem threshold_mul_mass_le (p : Law Ω) (b : Ω → ℝ)
    (hb : ∀ i, 0 ≤ b i) (B : ℝ) :
    B * p.mass (fun i => B < b i) ≤ p.expect b := by
  classical
  have hpoint : ∀ i, B * (if B < b i then (1 : ℝ) else 0) ≤ b i := by
    intro i
    by_cases h : B < b i
    · simpa [h] using h.le
    · simpa [h] using hb i
  have h := p.expect_mono hpoint
  simpa only [expect_mul_const, mass, restricted] using h

end Law

/--
The normalized good-bin theorem. Here `μ` is mean excess, `θ` is the
ratio `S/P`, `B` is the bin-size cutoff, and `K` is the excess cutoff.
The first-moment size condition is exactly what yields the Markov loss.
-/
theorem good_bin_mass
    (p : Law Ω) (b Y : Ω → ℝ) (μ θ B K : ℝ)
    (hμ : 0 < μ) (hθ : 0 < θ) (hB : 0 < B)
    (hK0 : 0 ≤ K) (hK : K ≤ μ / 4)
    (hb : ∀ i, 0 ≤ b i) (hY : ∀ i, 0 ≤ Y i)
    (hfirst : p.expect Y = μ)
    (hsecond : p.expect (fun i => (Y i) ^ 2) ≤ 2 * μ ^ 2 / θ)
    (hsize : p.expect b ≤ B * θ / 32) :
    θ / 8 ≤ p.mass (fun i => b i ≤ B ∧ K ≤ Y i) := by
  classical
  let E₁ : Ω → Prop := fun i => B < b i
  let E₂ : Ω → Prop := fun i => Y i < K
  let G : Ω → Prop := fun i => b i ≤ B ∧ K ≤ Y i
  have hbadprob : p.mass E₁ ≤ θ / 32 := by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      B * p.mass E₁ ≤ p.expect b := p.threshold_mul_mass_le b hb B
      _ ≤ B * θ / 32 := hsize
      _ = B * (θ / 32) := by ring
  have hsecond0 : 0 ≤ 2 * μ ^ 2 / θ := by positivity
  have hbadcs := p.restricted_sq_le Y E₁
  have hbadprod :
      p.expect (fun i => (Y i) ^ 2) * p.mass E₁ ≤
        (2 * μ ^ 2 / θ) * (θ / 32) :=
    mul_le_mul hsecond hbadprob (p.mass_nonneg E₁) hsecond0
  have hbadbound : (p.restricted Y E₁) ^ 2 ≤ (μ / 4) ^ 2 := by
    calc
      (p.restricted Y E₁) ^ 2 ≤
          p.expect (fun i => (Y i) ^ 2) * p.mass E₁ := hbadcs
      _ ≤ (2 * μ ^ 2 / θ) * (θ / 32) := hbadprod
      _ = (μ / 4) ^ 2 := by field_simp [ne_of_gt hθ]; ring
  have hbad : p.restricted Y E₁ ≤ μ / 4 := by
    exact (sq_le_sq₀ (p.restricted_nonneg hY E₁) (by positivity)).mp hbadbound
  have hsmall : p.restricted Y E₂ ≤ μ / 4 := by
    calc
      p.restricted Y E₂ ≤ p.expect (fun _ => K) := by
        apply p.expect_mono
        intro i
        by_cases h : Y i < K
        · simpa [E₂, h] using h.le
        · simpa [E₂, h] using hK0
      _ = K := p.expect_const K
      _ ≤ μ / 4 := hK
  have hcover : μ ≤ p.restricted Y E₁ + p.restricted Y E₂ + p.restricted Y G := by
    rw [← hfirst]
    unfold Law.restricted
    rw [← p.expect_add, ← p.expect_add]
    apply p.expect_mono
    intro i
    by_cases hlarge : B < b i
    · have hnot : ¬ b i ≤ B := not_le.mpr hlarge
      by_cases hlow : Y i < K
      · simpa [E₁, E₂, G, hlarge, hnot, hlow] using
          (le_add_of_nonneg_right (hY i) : Y i ≤ Y i + Y i)
      · simp [E₁, E₂, G, hlarge, hnot, hlow]
    · have hle : b i ≤ B := le_of_not_gt hlarge
      by_cases hlow : Y i < K
      · have hnot : ¬ K ≤ Y i := not_le.mpr hlow
        simp [E₁, E₂, G, hlarge, hle, hlow, hnot]
      · have hge : K ≤ Y i := le_of_not_gt hlow
        simp [E₁, E₂, G, hlarge, hle, hlow, hge]
  have hretained : μ / 2 ≤ p.restricted Y G := by linarith
  have hgoodcs := p.restricted_sq_le Y G
  have hgoodsq : (μ / 2) ^ 2 ≤ (2 * μ ^ 2 / θ) * p.mass G := by
    calc
      (μ / 2) ^ 2 ≤ (p.restricted Y G) ^ 2 :=
        (sq_le_sq₀ (by positivity) (p.restricted_nonneg hY G)).mpr hretained
      _ ≤ p.expect (fun i => (Y i) ^ 2) * p.mass G := hgoodcs
      _ ≤ (2 * μ ^ 2 / θ) * p.mass G :=
        mul_le_mul_of_nonneg_right hsecond (p.mass_nonneg G)
  have hscaled := mul_le_mul_of_nonneg_left hgoodsq hθ.le
  have hcancel : θ * ((2 * μ ^ 2 / θ) * p.mass G) = 2 * μ ^ 2 * p.mass G := by
    field_simp [ne_of_gt hθ]
  rw [hcancel] at hscaled
  have hμsq : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hfinal : μ ^ 2 * (θ / 8) ≤ μ ^ 2 * p.mass G := by nlinarith [hscaled]
  exact (mul_le_mul_iff_right₀ hμsq).mp hfinal

/--
The constants in Lemma 5, stated directly in the manuscript's variables.
This conclusion is the probability that a jointly sampled prime--label
bin is both small enough and has enough excess. The required joint
moment hypotheses remain explicit.
-/
theorem good_bin_mass_from_moments
    (p : Law Ω) (b Y : Ω → ℝ) (F M S P Δ : ℝ)
    (hF : 0 < F) (hM : 0 < M) (hS : 0 < S) (hP : 0 < P)
    (hΔ0 : 0 ≤ Δ) (hΔF : Δ ≤ F)
    (hb : ∀ i, 0 ≤ b i) (hY : ∀ i, 0 ≤ Y i)
    (hfirst : p.expect Y = F / P)
    (hsecond : p.expect (fun i => (Y i) ^ 2) ≤ 2 * F ^ 2 / (S * P))
    (hsize : p.expect b ≤ M / P) :
    S / (8 * P) ≤ p.mass (fun i => b i ≤ 32 * M / S ∧ Δ / (4 * P) ≤ Y i) := by
  have hnormsecond : p.expect (fun i => (Y i) ^ 2) ≤ 2 * (F / P) ^ 2 / (S / P) := by
    calc
      p.expect (fun i => (Y i) ^ 2) ≤ 2 * F ^ 2 / (S * P) := hsecond
      _ = 2 * (F / P) ^ 2 / (S / P) := by field_simp [ne_of_gt hP, ne_of_gt hS]
  have hnormsize : p.expect b ≤ (32 * M / S) * (S / P) / 32 := by
    calc
      p.expect b ≤ M / P := hsize
      _ = (32 * M / S) * (S / P) / 32 := by field_simp [ne_of_gt hP, ne_of_gt hS]
  have hnormK : Δ / (4 * P) ≤ (F / P) / 4 := by
    have h := div_le_div_of_nonneg_right hΔF (by positivity : 0 ≤ 4 * P)
    simpa [div_div, mul_comm] using h
  have h := good_bin_mass p b Y (F / P) (S / P) (32 * M / S) (Δ / (4 * P))
    (by positivity) (by positivity) (by positivity) (by positivity) hnormK
    hb hY hfirst hnormsecond hnormsize
  simpa [div_div, mul_comm] using h

/-- The prescribed sample size satisfies the one-bin sampling condition. -/
theorem sample_budget_suffices (M S P Δ : ℝ)
    (hP : 0 < P) (hΔ : M / S ≤ Δ) :
    8 * (32 * M / S) ≤ (1024 * P) * (Δ / (4 * P)) := by
  calc
    8 * (32 * M / S) = 256 * (M / S) := by ring
    _ ≤ 256 * Δ := mul_le_mul_of_nonneg_left hΔ (by norm_num)
    _ = (1024 * P) * (Δ / (4 * P)) := by field_simp [ne_of_gt hP]; ring

end

end PESS.DenseBin
