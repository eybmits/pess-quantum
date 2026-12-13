import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Exponentially small discarded mass

Columns are sampled independently from a finite law p. A discarded set
can be certified by finitely many centred, bounded sums. Tests can ignore
some positions, which also handles support caps on separate halves.
-/

namespace PESS.Concentration

noncomputable section
open Finset
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

def mass (p : A → ℝ) (x : I → A) : ℝ := ∏ i, p (x i)

/-- A centred observable bounded in absolute value by 1. -/
def Centred (p f : A → ℝ) : Prop :=
  (∀ a, |f a| ≤ 1) ∧ (∑ a, p a * f a) = 0

private theorem single_mgf {p f : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hn : ∑ a, p a = 1)
    (hf : Centred p f) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ a, p a * Real.exp (t * f a) ≤ Real.exp (t ^ 2) := by
  calc
    _ ≤ ∑ a, ((1 + t ^ 2) * p a + t * (p a * f a)) := by
      refine sum_le_sum ?_
      intro a _
      have ha : |t * f a| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (hf.1 a)
      have hs : (t * f a) ^ 2 ≤ t ^ 2 :=
        sq_le_sq.mpr (ha.trans (le_abs_self t))
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ha.trans ht'))).2
      have he : Real.exp (t * f a) ≤ 1 + t ^ 2 + t * f a := by linarith
      calc
        _ ≤ p a * (1 + t ^ 2 + t * f a) := mul_le_mul_of_nonneg_left he (hp a)
        _ = _ := by ring
    _ = t ^ 2 + 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hn, hf.2]; ring
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf [DecidableEq I] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) {f : I → A → ℝ} (hf : ∀ i, Centred p (f i))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ x : I → A, mass p x * Real.exp (t * ∑ i, f i (x i)) ≤
      Real.exp (Fintype.card I * t ^ 2) := by
  calc
    _ = ∏ i, ∑ a, p a * Real.exp (t * f i a) := by
      rw [Fintype.prod_sum (fun i (a : A) => p a * Real.exp (t * f i a))]
      refine sum_congr rfl ?_
      intro x _
      rw [mass, mul_sum, Real.exp_sum, prod_mul_distrib]
    _ ≤ ∏ _i : I, Real.exp (t ^ 2) := by
      exact prod_le_prod₀ (fun i _ => sum_nonneg
        (fun a _ => mul_nonneg (hp a) (Real.exp_nonneg _)))
        (fun i _ => single_mgf hp hn (hf i) ht ht')
    _ = _ := by rw [prod_const, card_univ, Real.exp_nat_mul]

/-- A union of centred upper tails has exponentially small probability.
The certificate only needs to cover the discarded set. -/
theorem discarded_mass {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hn : ∑ a, p a = 1)
    (s : Finset (I → A)) (f : J → I → A → ℝ) (hf : ∀ j i, Centred p (f j i))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hbad : ∀ x ∈ s, ∃ j, (Fintype.card I : ℝ) * ε ≤ ∑ i, f j i (x i)) :
    ∑ x ∈ s, mass p x ≤ (Fintype.card J : ℝ) *
      Real.exp (-(Fintype.card I : ℝ) * ε ^ 2 / 4) := by
  classical
  let t := ε / 2
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  let B := t * ((Fintype.card I : ℝ) * ε)
  let score (j : J) (x : I → A) := mass p x * Real.exp (t * ∑ i, f j i (x i))
  have hm (x : I → A) : 0 ≤ mass p x := prod_nonneg (fun _ _ => hp _)
  have hs (j : J) (x : I → A) : 0 ≤ score j x := mul_nonneg (hm x) (Real.exp_nonneg _)
  apply le_of_mul_le_mul_right _ (Real.exp_pos B)
  calc
    _ = ∑ x ∈ s, mass p x * Real.exp B := sum_mul ..
    _ ≤ ∑ x ∈ s, ∑ j, score j x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨j, hj⟩ := hbad x hx
      have h : mass p x * Real.exp B ≤ score j x :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj ht)) (hm x)
      exact h.trans (single_le_sum (fun k _ => hs k x) (mem_univ j))
    _ = ∑ j, ∑ x ∈ s, score j x := sum_comm
    _ ≤ ∑ _j : J, Real.exp (Fintype.card I * t ^ 2) := by
      apply sum_le_sum
      intro j _
      have h : ∑ x ∈ s, score j x ≤ ∑ x, score j x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hs j x)
      exact h.trans (product_mgf hp hn (hf j) ht ht')
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      unfold B t
      ring

section Frequencies

variable [DecidableEq A]

/-- Difference between the empirical count and its expected value,
expressed as a sum of centred terms. -/
def indicator (p : A → ℝ) (a b : A) : ℝ := (if b = a then 1 else 0) - p a

theorem indicator_centred {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (a : A) : Centred p (indicator p a) := by
  constructor
  · intro b
    have hu : p a ≤ 1 := (single_le_sum (fun j _ => hp j) (mem_univ a)).trans_eq hn
    have hl := hp a
    unfold indicator
    split <;> rw [abs_le] <;> constructor <;> linarith
  · simp only [indicator, mul_sub, sum_sub_distrib, ← sum_mul, hn]
    simp [mul_ite]

omit [DecidableEq A] in
theorem Centred.neg {p f : A → ℝ} (h : Centred p f) :
    Centred p (fun a => -f a) := by
  exact ⟨fun a => by simpa using h.1 a, by simp only [mul_neg, sum_neg_distrib, h.2, neg_zero]⟩

def empirical (x : I → A) (a : A) : ℝ :=
  (#{i | x i = a} : ℝ) / Fintype.card I

omit [Fintype A] in
theorem indicator_sum [Nonempty I] (p : A → ℝ) (x : I → A) (a : A) :
    ∑ i, indicator p a (x i) = (Fintype.card I : ℝ) * (empirical x a - p a) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [indicator, empirical, sum_sub_distrib, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hn]

/-- Both signs of every frequency test, with no alphabet-size dependence in
the exponent. -/
theorem frequency_tail [Nonempty I] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (s : Finset (I → A)) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hbad : ∀ x ∈ s, ∃ a, ε ≤ |empirical x a - p a|) :
    ∑ x ∈ s, mass p x ≤ (Fintype.card A : ℝ) * 2 *
      Real.exp (-(Fintype.card I : ℝ) * ε ^ 2 / 4) := by
  let f (j : A × Bool) (_i : I) (b : A) : ℝ :=
    if j.2 then indicator p j.1 b else -indicator p j.1 b
  have hf : ∀ j i, Centred p (f j i) := by
    rintro ⟨a, flag⟩ i
    cases flag
    · exact (indicator_centred hp hn a).neg
    · exact indicator_centred hp hn a
  have hb : ∀ x ∈ s, ∃ j, (Fintype.card I : ℝ) * ε ≤ ∑ i, f j i (x i) := by
    intro x hx
    obtain ⟨a, ha⟩ := hbad x hx
    have nn : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    rcases le_abs.mp ha with h | h
    · refine ⟨(a, true), ?_⟩
      change _ ≤ ∑ i, indicator p a (x i)
      rw [indicator_sum]
      exact mul_le_mul_of_nonneg_left h nn
    · refine ⟨(a, false), ?_⟩
      change _ ≤ ∑ i, -indicator p a (x i)
      rw [sum_neg_distrib, indicator_sum, ← mul_neg]
      exact mul_le_mul_of_nonneg_left h nn
  simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    using discarded_mass hp hn s f hf ε hε hε' hb

/-- Finitely many continuous empirical tests with strict slack discard
exponentially little mass. The rate is chosen before the number of samples. -/
theorem continuous_tests {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (T : J → (A → ℝ) → ℝ) (u : J → ℝ)
    (hc : ∀ j, ContinuousAt (T j) p) (hu : ∀ j, T j p < u j) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : Type} [Fintype N] [Nonempty N] (s : Finset (N → A)),
      (∀ x ∈ s, ∃ j, u j ≤ T j (empirical x)) →
      ∑ x ∈ s, mass p x ≤ (Fintype.card A : ℝ) * 2 * Real.exp (-(Fintype.card N : ℝ) * c) := by
  have hh : ∀ᶠ q in nhds p, ∀ j, T j q < u j :=
    Filter.eventually_all.mpr fun j => (hc j).eventually_lt continuousAt_const (hu j)
  obtain ⟨δ, hδ, hq⟩ := Metric.mem_nhds_iff.mp hh
  let ε := min δ 1
  have he : 0 < ε := lt_min hδ zero_lt_one
  refine ⟨ε ^ 2 / 4, by positivity, ?_⟩
  intro N _ _ s hs
  rw [← mul_div_assoc]
  apply frequency_tail hp hn s ε he (min_le_right _ _)
  intro x hx
  obtain ⟨j, hj⟩ := hs x hx
  by_contra! h
  have hh' : empirical x ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro a
    rw [Real.dist_eq]
    exact (h a).trans_le (min_le_left _ _)
  exact (hq hh' j).not_ge hj

end Frequencies

section Observables

variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

def average (f : A → ℝ) (q : A → ℝ) := ∑ a, q a * f a

theorem continuous_average (f : A → ℝ) : Continuous (average f) := by
  exact continuous_finsetSum univ fun a _ => (show Continuous (fun q : A → ℝ => q a) from continuous_apply a).mul_const (f a)

theorem empirical_average [DecidableEq A] (x : I → A) (f : A → ℝ) :
    average f (empirical x) = (∑ i, f (x i)) / Fintype.card I := by
  calc
    _ = ∑ a, ∑ i, if x i = a then f a * (Fintype.card I : ℝ)⁻¹ else 0 := by
      unfold average
      apply sum_congr rfl
      intro a _
      rw [empirical, ← sum_boole, div_eq_mul_inv, sum_mul, sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [sum_comm, div_eq_mul_inv, sum_mul]
      simp

/-- Law obtained by applying one fixed statistic to a column. -/
def marginal (g : A → B) (q : A → ℝ) (b : B) :=
  average (fun a => if g a = b then 1 else 0) q

omit [Fintype B] in
theorem empirical_marginal [DecidableEq A] (g : A → B) (x : I → A) :
    marginal g (empirical x) = empirical (g ∘ x) := by
  funext b
  rw [marginal, empirical_average, sum_boole]
  rfl

/-- Entropy in bits, continuous even where some symbols have probability zero. -/
def entropy (g : A → B) (q : A → ℝ) :=
  (∑ b, Real.negMulLog (marginal g q b)) / Real.log 2

theorem continuous_entropy (g : A → B) : Continuous (entropy g) := by
  unfold entropy
  apply Continuous.div_const
  apply continuous_finsetSum
  intro b _
  exact Real.continuous_negMulLog.comp (continuous_average (fun a => if g a = b then 1 else 0))

def conditionalEntropy (g : A → B) (h : A → C) (q : A → ℝ) :=
  entropy (fun a => (h a, g a)) q - entropy h q

theorem continuous_conditionalEntropy (g : A → B) (h : A → C) :
    Continuous (conditionalEntropy g h) :=
  (continuous_entropy (fun a => (h a, g a))).sub (continuous_entropy h)

/-- The upper tail of average log likelihood controls overweight matrices.
The sample is assumed to lie in the support of the column law. -/
theorem empirical_log_mass [DecidableEq A] (p : A → ℝ) (x : I → A)
    (hx : ∀ i, p (x i) ≠ 0) :
    average (fun a => Real.log (p a)) (empirical x) =
      Real.log (mass p x) / Fintype.card I := by
  rw [empirical_average, mass, Real.log_prod (fun i _ => hx i)]

/-- A support test can be restricted to either half of the positions.
Use the indicator that the selected row is nonzero for w. The threshold
exceeds its expectation by at least δ. -/
theorem masked_support {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hn : ∑ a, p a = 1)
    (s : Finset (I → A)) (F : J → Finset I)
    (hF : ∀ j, (Fintype.card I : ℝ) ≤ 3 * (F j).card)
    (w : J → A → ℝ) (hw : ∀ j a, 0 ≤ w j a ∧ w j a ≤ 1)
    (z δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hslack : ∀ j, average (w j) p + δ ≤ z)
    (hbad : ∀ x ∈ s, ∃ j, (F j).card * z ≤ ∑ i ∈ F j, w j (x i)) :
    ∑ x ∈ s, mass p x ≤ (Fintype.card J : ℝ) *
      Real.exp (-(Fintype.card I : ℝ) * (δ / 3) ^ 2 / 4) := by
  classical
  let f (j : J) (i : I) (a : A) :=
    if i ∈ F j then w j a - average (w j) p else 0
  have hf : ∀ j i, Centred p (f j i) := by
    intro j i
    by_cases hi : i ∈ F j
    · have h0 : 0 ≤ average (w j) p :=
        sum_nonneg (fun a _ => mul_nonneg (hp a) (hw j a).1)
      have h1 : average (w j) p ≤ 1 :=
        (sum_le_sum (fun a _ => mul_le_of_le_one_right (hp a) (hw j a).2)).trans_eq hn
      constructor
      · intro a
        simp only [f, ite_eq_left hi, abs_le]
        constructor <;> linarith [(hw j a).1, (hw j a).2]
      · simp only [f, ite_eq_left hi, mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul]
        exact sub_self _
    · simp [Centred, f, hi]
  apply discarded_mass hp hn s f hf (δ / 3) (by linarith) (by linarith)
  intro x hx
  obtain ⟨j, hj⟩ := hbad x hx
  refine ⟨j, ?_⟩
  have he : ∑ i, f j i (x i) = ∑ i ∈ F j, (w j (x i) - average (w j) p) := by
    unfold f
    rw [← sum_filter]
    simp
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hsize := mul_le_mul_of_nonneg_right (hF j) hd.le
  have hmargin := mul_le_mul_of_nonneg_left (hslack j) (Nat.cast_nonneg (α := ℝ) (F j).card)
  linarith

end Observables

#print axioms discarded_mass
#print axioms frequency_tail
#print axioms continuous_tests
#print axioms empirical_marginal
#print axioms continuous_average
#print axioms continuous_entropy
#print axioms continuous_conditionalEntropy
#print axioms empirical_log_mass
#print axioms masked_support

end
end PESS.Concentration
