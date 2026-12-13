import Mass
import Mathlib.Analysis.SpecificLimits.Normed

/-!
## Transferring a failure estimate from full boxes to ordered legal lists

The side lengths may differ by coordinate. We bound the number of good-mass
failures by summing over complete boxes that meet the legal region. The proof
then adds the exceptional probability from the sixteen-row column law.
-/

namespace PESS.ClassicalMass.Transfer
open Finset Classical
noncomputable section

variable {n R t m : ℕ}

abbrev Point (n : ℕ) := Fin n → ℕ
abbrev Offset (s : Point n) := (i : Fin n) → Fin (s i)

def index (s x : Point n) (i : Fin n) := (x i - 1) / s i

def point (s b : Point n) (v : Offset s) (i : Fin n) :=
  s i * b i + (v i).val + 1

def offset (s x : Point n) (hs : ∀ i, 0 < s i) : Offset s :=
  fun i => ⟨(x i - 1) % s i, Nat.mod_lt _ (hs i)⟩

theorem point_index (s x : Point n) (hs : ∀ i, 0 < s i) (hx : ∀ i, 0 < x i) :
    point s (index s x) (offset s x hs) = x := by
  funext i
  simp only [point, index, offset, Nat.div_add_mod, Nat.sub_add_cancel (hx i)]

theorem index_point (s b : Point n) (hs : ∀ i, 0 < s i) (v : Offset s) :
    index s (point s b v) = b := by
  funext i
  simp [index, point, Nat.mul_add_div (hs i), Nat.div_eq_of_lt (v i).isLt]

theorem offset_point (s b : Point n) (hs : ∀ i, 0 < s i) (v : Offset s) :
    offset s (point s b v) hs = v := by
  funext i
  apply Fin.ext
  simp [offset, point, Nat.mod_eq_of_lt (v i).isLt]

/-- Indices of all boxes that intersect the ordered positive simplex. -/
def boxes (s : Point n) (R : ℕ) :=
  univ.image (fun a : Legal n R => index s a.val)

theorem index_mem (s : Point n) (a : Legal n R) : index s a.val ∈ boxes s R :=
  mem_image_of_mem _ (mem_univ a)

theorem covered (s : Point n) (hsum : ∑ i, s i ≤ t)
    (b : ↥(boxes s R)) (v : Offset s) : ∑ i, point s b.val v i ≤ R+t := by
  obtain ⟨a, _, ha⟩ := mem_image.mp b.property
  rw [← ha]
  calc
    _ ≤ ∑ i, (a.val i + s i) := by
      apply sum_le_sum
      intro i _
      unfold point index
      have := Nat.mul_div_le (a.val i - 1) (s i)
      have := (v i).isLt
      omega
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add a.property.2 hsum

theorem cover_card (s : Point n) (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i ≤ t) :
    Fintype.card ↥(boxes s R) * Fintype.card (Offset s) ≤ (R+t).choose n := by
  let f (z : ↥(boxes s R) × Offset s) : Legal n (R+t) :=
    ⟨point s z.1.val z.2, fun _ => Nat.succ_pos _, covered s hsum z.1 z.2⟩
  have hf : Function.Injective f := by
    intro x y he
    have e : point s x.1.val x.2 = point s y.1.val y.2 := congrArg Subtype.val he
    apply Prod.ext
    · apply Subtype.ext
      simpa only [index_point s _ hs] using congrArg (index s) e
    · simpa only [offset_point] using congrArg (fun z => offset s z hs) e
  simpa only [Fintype.card_prod, legal_card] using Fintype.card_le_of_injective f hf

def count {A : Type} [Fintype A] (p : A → Prop) : ℝ :=
  Fintype.card {a // p a}

def perBox (s : Point n) (R : ℕ) (p : Point n → Prop) (ε : ℝ) : Prop :=
  ∀ b ∈ boxes s R, count (fun v => p (point s b v)) ≤ ε * Fintype.card (Offset s)

/-- Sum a local bound without conditioning any box on legality. -/
theorem transfer (s : Point n) (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i ≤ t)
    (p : Point n → Prop) {ε : ℝ} (hε : 0 ≤ ε) (h : perBox s R p ε) :
    count (fun a : Legal n R => p a.val) ≤ ε * ((R+t).choose n : ℝ) := by
  let X := {a : Legal n R // p a.val}
  let fibre (b : ↥(boxes s R)) := {v : Offset s // p (point s b.val v)}
  let f (x : X) : Sigma fibre :=
    ⟨⟨index s x.val.val, index_mem s x.val⟩, ⟨offset s x.val.val hs, by
      simpa only [point_index s _ hs x.val.property.1] using
        (show p x.val.val from x.property)⟩⟩
  let g (y : Sigma fibre) := point s y.1.val y.2.val
  have hg (x : X) : g (f x) = x.val.val := point_index s _ hs x.val.property.1
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (Subtype.ext ((hg a).symm.trans ((congrArg g he).trans (hg b))))
  calc
    _ ≤ (Fintype.card (Sigma fibre) : ℝ) :=
      Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)
    _ = ∑ b : ↥(boxes s R), (Fintype.card (fibre b) : ℝ) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _ : ↥(boxes s R), ε * Fintype.card (Offset s) :=
      sum_le_sum fun b _ => h b.val b.property
    _ = ε * ↑(Fintype.card ↥(boxes s R) * Fintype.card (Offset s)) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Nat.cast_mul, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cover_card s hs hsum)) hε

/-- Compare the two simplex sizes factor by factor. The parameter d is a
common lower bound on the denominators in the product. -/
theorem growth_nat (n R t d : ℕ) (hd : d+n ≤ R+1) (hn : n ≤ R) :
    d^n * (R+t).choose n ≤ (d+t)^n * R.choose n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have step : d * (R+t-k) ≤ (d+t) * (R-k) := by
      have ha : R+t-k = R-k+t := by omega
      rw [ha, mul_add, add_mul]
      exact Nat.add_le_add_left (by rw [mul_comm d t]; exact Nat.mul_le_mul_left _ (by omega)) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc, mul_assoc ((d+t)^_), Nat.choose_succ_right_eq, Nat.choose_succ_right_eq,
      pow_succ, pow_succ]
    calc
      _ = d^k * (R+t).choose k * (d * (R+t-k)) := by ring
      _ ≤ (d+t)^k * R.choose k * ((d+t) * (R-k)) :=
        Nat.mul_le_mul (ih (by omega) (by omega)) step
      _ = _ := by ring

def growth (n R t : ℕ) : ℝ := (1 + (t : ℝ) / ↑(R+1-n))^n

theorem growth_bound (n R t : ℕ) (hn : n ≤ R) :
    ((R+t).choose n : ℝ) ≤ growth n R t * R.choose n := by
  let d := R+1-n
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (by unfold d; omega)
  have hc : (d:ℝ)^n * (↑((R+t).choose n):ℝ) ≤
      ((d:ℝ) + t)^n * (R.choose n : ℝ) := by
    exact_mod_cast growth_nat n R t d (by unfold d; omega) hn
  change _ ≤ (1 + (t:ℝ) / d)^n * _
  rw [add_div' _ _ _ hd.ne', one_mul, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm _ ((d:ℝ)^n)]
  exact hc

/-- Natural choice for the enlargement when every side is at most S/n⁴. -/
theorem total_side (s : Point n) (hn : 0 < n) (h : ∀ i, s i * n^4 ≤ R) :
    ∑ i, s i ≤ (R+n^3-1)/n^3 := by
  have hsum : (∑ i, s i) * n^4 ≤ n * R := by
    rw [sum_mul]
    simpa using sum_le_sum (s := univ) (fun i _ => h i)
  have hs : (∑ i, s i) * n^3 ≤ R := by
    rw [pow_succ n 3, ← mul_assoc, mul_comm n R] at hsum
    exact Nat.le_of_mul_le_mul_right hsum hn
  have : 0 < n^3 := by positivity
  exact (Nat.le_div_iff_mul_le this).mpr (by omega)

private theorem reindex (A B : Type) (f : Fintype A) (g : Fintype B) (e : A = B) :
    @Fintype.card A f = @Fintype.card B g :=
  @Fintype.card_congr' A B f g e

theorem split_count {A : Type} [Fintype A] (p q : A → Prop) :
    count p ≤ count (fun x => p x ∧ q x) + count (fun x => ¬q x) := by
  let f (x : {a // p a}) : {a // p a ∧ q a} ⊕ {a // ¬q a} :=
    if h : q x.val then Sum.inl ⟨x.val,x.property,h⟩ else Sum.inr ⟨x.val,h⟩
  let g : {a // p a ∧ q a} ⊕ {a // ¬q a} → A := Sum.elim Subtype.val Subtype.val
  have hg (x : {a // p a}) : g (f x) = x.val := by
    unfold f
    split <;> rfl
  have hf : Function.Injective f :=
    fun {x y} he => Subtype.ext ((hg x).symm.trans ((congrArg g he).trans (hg y)))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum] at h
  unfold count
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply h.trans
  exact Nat.add_le_add (le_of_eq (reindex _ _ _ _ rfl)) (le_of_eq (reindex _ _ _ _ rfl))

def fraction {A : Type} [Fintype A] (p : A → Prop) := count p / Fintype.card A

/-- Allow an uncontrolled exceptional set where q fails. -/
theorem transfer_fraction (s : Point n) (hs : ∀ i, 0 < s i)
    (hsum : ∑ i, s i ≤ t) (hn : n ≤ R) (p q : Point n → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (h : perBox s R (fun x => p x ∧ q x) ε) :
    fraction (fun a : Legal n R => p a.val) ≤ ε * growth n R t +
      fraction (fun a : Legal n R => ¬q a.val) := by
  have hp : (0:ℝ) < Fintype.card (Legal n R) := by
    rw [legal_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos hn)
  have ht := transfer s hs hsum _ hε h
  have hbound : count (fun a : Legal n R => p a.val ∧ q a.val) ≤
      ε * growth n R t * Fintype.card (Legal n R) := by
    rw [legal_card, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (growth_bound n R t hn) hε)
  unfold fraction
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact (split_count _ (fun a : Legal n R => q a.val)).trans (add_le_add_left hbound _)

theorem budget_large (m : ℕ) : m+6 ≤ budget m := by
  have h : m+6+2 ≤ 2^(m+6) := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [show k+1+6 = k+6+1 by omega, pow_succ]
      omega
  unfold budget
  omega

/-- Good mass refers to the first m weights and ignores the last six. -/
def goodMass (x : Point (m+6)) : Prop :=
  1 / (10 * (population m : ℝ)) ≤
    solvedWeight (fun i : Fin m => x (Fin.castAdd 6 i)) total (mixture total base)

theorem low_mass_fraction (m : ℕ) (hm : 10 ≤ m) :
    fraction (fun a : Legal (m+6) (budget m) => ¬ goodMass a.val) ≤
      ((m+6 : ℕ) : ℝ) * ((65535:ℝ)/65536)^(m+6) := by
  have hp : (0:ℝ) < Fintype.card (Legal (m+6) (budget m)) := by
    rw [legal_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos (budget_large _))
  have hc : count (fun a : Legal (m+6) (budget m) => ¬goodMass a.val) =
      (Fintype.card {a : Legal (m+6) (budget m) //
        solvedWeight (retained a) total (mixture total base) <
          1 / (10 * (population m : ℝ))} : ℝ) := by
    apply congrArg Nat.cast
    refine reindex _ _ _ _ ?_
    simp only [goodMass, not_le]
    rfl
  unfold fraction
  rw [hc, div_le_iff₀ hp, div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm _ ((65536:ℝ)^(m+6))]
  exact_mod_cast uniform_legal_sixteen m hm

/-- Complete finite transfer for the failure predicate on the ordered list.
All boxes meeting the legal region use their entire product of offsets. -/
theorem uniform_legal_failure (m : ℕ) (hm : 10 ≤ m)
    (s : Point (m+6)) (hs : ∀ i, 0 < s i)
    (hside : ∀ i, s i * (m+6)^4 ≤ budget m)
    (fail : Point (m+6) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : perBox s (budget m) (fun x => fail x ∧ goodMass x) ε) :
    fraction (fun a : Legal (m+6) (budget m) => fail a.val) ≤
      ε * growth (m+6) (budget m) ((budget m + (m+6)^3 - 1) / (m+6)^3) +
      ((m+6 : ℕ) : ℝ) * ((65535:ℝ)/65536)^(m+6) := by
  exact (transfer_fraction s hs (total_side s (by omega) hside) (budget_large m)
    fail goodMass hε h).trans (add_le_add_right (low_mass_fraction m hm) _)

/-! ### A vanishing uniform box estimate suffices -/

private theorem budget_quadratic (m : ℕ) : (m+6)^2 ≤ budget m := by
  have h : (m+6)^2+2 ≤ 2^(m+6) := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [show k+1+6 = k+6+1 by omega, pow_succ 2 (k+6)]
      nlinarith
  unfold budget
  omega

private theorem ceiling_small (n R : ℕ) (hn : 2 ≤ n) (hr : n^2 ≤ R) :
    n^2*((R+n^3-1)/n^3) ≤ 4*(R+1-n) := by
  let t := (R+n^3-1)/n^3
  have h1 : t * n^3 ≤ R + n^3 :=
    (Nat.div_mul_le_self (R+n^3-1) (n^3)).trans (Nat.sub_le _ _)
  have h2 : (t-1) * n^3 ≤ R := by
    rw [Nat.sub_mul, one_mul]
    omega
  have h3 : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := (Nat.mul_le_mul_left (t-1) h3).trans h2
  rw [Nat.sub_mul, one_mul, mul_comm t (n^2)] at h4
  have h5 : 2*n ≤ n^2 := by nlinarith
  change n^2*t ≤ _
  omega

/-- Bernoulli's inequality controls the loss from completing boundary boxes. -/
theorem growth_le (n R t : ℕ) (hn : 8 ≤ n) (hR : n ≤ R)
    (ht : n^2*t ≤ 4*(R+1-n)) : growth n R t ≤ 1 + 8/(n:ℝ) := by
  let δ : ℝ := (t:ℝ) / ↑(R+1-n)
  have hd : (0:ℝ) < ↑(R+1-n) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h : (n:ℝ) * δ ≤ 4 / n := by
    unfold δ
    rw [← mul_div_assoc, div_le_div_iff₀ hd hp,
      show (n:ℝ) * t * n = (n:ℝ)^2*t by ring]
    exact_mod_cast ht
  have hu : 4 / (n:ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  have hlo : δ ≤ 1 := by nlinarith
  have hb : 1 - 4/(n:ℝ) ≤ (1 - δ)^n := by
    have hh := one_add_mul_le_pow (a := -δ) (by linarith) n
    rw [sub_eq_add_neg 1 δ]
    linarith
  have hc : (1+δ)^n * (1-δ)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hlo))
      (by nlinarith)
  change (1+δ)^n ≤ _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 - 4/n by linarith)
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ (1+δ)^n by positivity)).trans
  apply hc.trans
  field_simp
  nlinarith

open Filter Topology

theorem growth_limit :
    Tendsto (fun m => growth (m+6) (budget m) ((budget m+(m+6)^3-1)/(m+6)^3))
      atTop (𝓝 1) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp
      (tendsto_add_atTop_nat 6)).const_add 1
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun _ => one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact growth_le (m+6) (budget m) _ (by omega) (budget_large _)
      (ceiling_small _ _ (by omega) (budget_quadratic m))

/-- A common sequence of upper bounds tending to zero on all full boxes
implies vanishing failure over uniform legal ordered lists. -/
theorem uniform_legal_limit
    (s : ∀ m : ℕ, Point (m+6))
    (fail : ∀ m : ℕ, Point (m+6) → Prop) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, (∀ i, 0 < s m i) ∧
      (∀ i, s m i * (m+6)^4 ≤ budget m) ∧ 0 ≤ ε m ∧
      perBox (s m) (budget m) (fun x => fail m x ∧ goodMass x) (ε m)) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) => fail m a.val))
      atTop (𝓝 0) := by
  have exc := (tendsto_self_mul_const_pow_of_lt_one
    (r := (65535:ℝ)/65536) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 6)
  have err := (hε.mul growth_limit).add exc
  simp only [zero_mul, zero_add, Function.comp_apply] at err
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err
  · exact Eventually.of_forall (fun _ => by unfold fraction count; positivity)
  · filter_upwards [h, eventually_ge_atTop 10] with m hh hm
    obtain ⟨hs,hside,he,hbox⟩ := hh
    exact uniform_legal_failure m hm _ hs hside _ he hbox

end
end PESS.ClassicalMass.Transfer

#print axioms PESS.ClassicalMass.Transfer.cover_card
#print axioms PESS.ClassicalMass.Transfer.growth_bound
#print axioms PESS.ClassicalMass.Transfer.transfer_fraction
#print axioms PESS.ClassicalMass.Transfer.uniform_legal_failure
#print axioms PESS.ClassicalMass.Transfer.growth_limit
#print axioms PESS.ClassicalMass.Transfer.uniform_legal_limit
