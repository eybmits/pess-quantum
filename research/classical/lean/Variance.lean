import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Weighted collision search with balanced labels

The representation index ranges over the matrices surviving the analytical
restrictions, with zero weights allowed to indicate a failed exact test.
A label is the *entire* admissible assignment across the tree. Each exact
representation specifies a unique label. No independence of labels within
one assignment is assumed.

This file proves the moment identity and the final probability argument.
The combinatorial estimates on its numerical inputs are separate obligations.
-/
namespace PESS.ClassicalSurvival
open Filter Topology
noncomputable section
set_option maxHeartbeats 800000

variable {A R L : Type} [Fintype A] [Fintype R] [Fintype L]

/-- Uniform average on a finite sample space. -/
def avg (f : A → ℝ) : ℝ := (∑ a, f a) / (Fintype.card A : ℝ)

theorem avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (by positivity)

theorem avg_add (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_div (f : A → ℝ) (x : ℝ) :
    avg (fun a => f a / x) = avg f / x := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem avg_const [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have ha : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_eq_iff ha.ne').2 (mul_comm _ _)

variable [DecidableEq L]

/-- W, the mass before labels. -/
def mass (w : R → ℝ) := ∑ r, w r

/-- Z, the mass of matrices consistent with an assignment. -/
def kept (w : R → ℝ) (label : R → L) (l : L) :=
  ∑ r, if l = label r then w r else 0

/-- The normalized pair contribution. -/
def pair (w : R → ℝ) (label : R → L) : ℝ :=
  ∑ r, ∑ s, w r * w s * ((if label r = label s then (Fintype.card L : ℝ) else 0) - 1)

theorem kept_sum (w : R → ℝ) (label : R → L) :
    ∑ l, kept w label l = mass w := by
  unfold kept mass
  rw [Finset.sum_comm]
  simp

theorem kept_mean (w : R → ℝ) (label : R → L) :
    avg (kept w label) = mass w / Fintype.card L := by
  rw [avg, kept_sum]

theorem kept_square (w : R → ℝ) (label : R → L) :
    ∑ l, kept w label l ^ 2 =
      ∑ r, ∑ s, w r * (if label r = label s then w s else 0) := by
  calc
    _ = ∑ l : L, ∑ r, if l = label r then w r * kept w label l else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [sq]
      conv_lhs => lhs; unfold kept
      simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ r, w r * kept w label (label r) := by
      rw [Finset.sum_comm]
      simp
    _ = _ := by simp only [kept, Finset.mul_sum]

theorem pair_formula (w : R → ℝ) (label : R → L) :
    pair w label = (Fintype.card L : ℝ) * (∑ l, kept w label l ^ 2) - mass w ^ 2 := by
  rw [kept_square, sq (mass w)]
  unfold pair mass
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  split <;> ring

/-- This quantity is |L|² times the conditional label variance. -/
theorem conditional_variance [Nonempty L] (w : R → ℝ) (label : R → L) :
    avg (fun l => ((Fintype.card L : ℝ) * kept w label l - mass w) ^ 2) =
      pair w label := by
  have hp : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  rw [pair_formula, avg, div_eq_iff hp.ne']
  simp_rw [sub_sq, mul_pow]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, kept_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  ring

open Classical in
/-- Indicator of an event. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := ite_eq_left hp
theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := ite_eq_right hp
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

omit [Fintype L] in
/-- Missing all positive-weight exact representations implies zero kept mass. -/
theorem kept_zero (w : R → ℝ) (label : R → L) (l : L) (hw : ∀ r, 0 ≤ w r)
    (miss : ¬∃ r, 0 < w r ∧ label r = l) : kept w label l = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split
  · rename_i h
    exact le_antisymm (le_of_not_gt (fun hp => miss ⟨r,hp,h.symm⟩)) (hw r)
  · rfl

/-- A trial is charged as a failure if it overruns or misses all positive
representations. Extra answers outside the typical set are not needed. -/
def miss (w : R → ℝ) (label : R → L) (work : L → ℝ) (cap : ℝ) (l : L) : ℝ :=
  ind (cap < work l ∨ ¬∃ r, 0 < w r ∧ label r = l)

/-- W₀ is the mass before discarding atypical matrices. -/
theorem pointwise (w : R → ℝ) (label : R → L) (work : L → ℝ) (cap W₀ τ : ℝ)
    (hw : ∀ r, 0 ≤ w r) (ht : ∀ l, 0 ≤ work l) (hc : 0 < cap)
    (hW : mass w ≤ W₀) (hτ : 0 < τ) (l : L) :
    miss w label work cap l ≤
      ind (W₀ < 2 * τ) + (W₀ - mass w) / τ +
      ((Fintype.card L : ℝ) * kept w label l - mass w) ^ 2 / τ ^ 2 +
      work l / cap := by
  have nb := ind_nonneg (W₀ < 2 * τ)
  have nd := div_nonneg (sub_nonneg.mpr hW) hτ.le
  have nv := div_nonneg (sq_nonneg ((Fintype.card L : ℝ) * kept w label l - mass w)) (sq_nonneg τ)
  have nc := div_nonneg (ht l) hc.le
  unfold miss ind
  split
  · rename_i h
    rw [← ind.eq_def]
    rcases h with over | no
    · have h₁ := (one_le_div hc).mpr over.le
      linarith
    by_cases small : W₀ < 2 * τ
    · have h₁ := ind_true small
      linarith
    by_cases discarded : τ ≤ W₀ - mass w
    · have h₁ := (one_le_div hτ).mpr discarded
      linarith
    have low : τ ≤ mass w := by linarith
    have one : 1 ≤ ((Fintype.card L : ℝ) * kept w label l - mass w) ^ 2 / τ ^ 2 := by
      rw [kept_zero w label l hw no, mul_zero, zero_sub, neg_sq, one_le_div (sq_pos_of_pos hτ)]
      exact sq_le_sq' (by linarith) low
    linarith
  · rw [← ind.eq_def]
    linarith

/-- Expectation over a uniformly chosen *whole* label array, with the
variance already expanded as an exact weighted sum over pairs. -/
theorem conditional_failure [Nonempty L] (w : R → ℝ) (label : R → L)
    (work : L → ℝ) (cap W₀ τ : ℝ)
    (hw : ∀ r, 0 ≤ w r) (ht : ∀ l, 0 ≤ work l) (hc : 0 < cap)
    (hW : mass w ≤ W₀) (hτ : 0 < τ) :
    avg (miss w label work cap) ≤
      ind (W₀ < 2 * τ) + (W₀ - mass w) / τ + pair w label / τ ^ 2 + avg work / cap := by
  apply (avg_mono (pointwise w label work cap W₀ τ hw ht hc hW hτ)).trans
  rw [avg_add, avg_add, avg_const, avg_div, conditional_variance, avg_div]

/-- Difference of expectations charged to the excess mass of the actual
label distribution over the uniform one. For probability laws this is TV. -/
def bias (p : L → ℝ) := ∑ l, max (p l - 1 / (Fintype.card L : ℝ)) 0

omit [DecidableEq L] in
theorem change_labels (p : L → ℝ) (event : L → Prop) :
    (∑ l, p l * ind (event l)) ≤ avg (fun l => ind (event l)) + bias p := by
  unfold avg bias
  simp only [div_eq_mul_inv, one_mul]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  by_cases h : event l
  · rw [ind_true h, mul_one, one_mul]
    linarith [le_max_left (p l - (Fintype.card L : ℝ)⁻¹) 0]
  · rw [ind_false h, mul_zero, zero_mul, zero_add]
    exact le_max_right _ _

/-! ## Averaging over the input and letting its length grow -/

/-- A finite weighted search at one length. The sample space A can consist
of prefixes with repetitions to encode the law induced by the complete input.
The label law may depend on a. The work bound is tested before accepting a
hit. The hypotheses here are local positivity and normalization, without
any concentration assumptions. -/
structure Trial (A R L : Type) [Fintype R] [Fintype L] where
  w : A → R → ℝ
  label : A → R → L
  work : A → L → ℝ
  law : A → L → ℝ
  raw : A → ℝ
  τ : ℝ
  cap : ℝ
  weight_pos : ∀ a r, 0 ≤ w a r
  work_pos : ∀ a l, 0 ≤ work a l
  law_pos : ∀ a l, 0 ≤ law a l
  law_total : ∀ a, ∑ l, law a l = 1
  discard_pos : ∀ a, mass (w a) ≤ raw a
  scale_pos : 0 < τ
  cap_pos : 0 < cap

namespace Trial

variable (P : Trial A R L)

def failure : ℝ :=
  avg fun a => ∑ l, P.law a l * miss (P.w a) (P.label a) (P.work a) P.cap l

def lowMass : ℝ := avg fun a => ind (P.raw a < 2 * P.τ)
def waste : ℝ := (avg fun a => P.raw a - mass (P.w a)) / P.τ
def second : ℝ := (avg fun a => pair (P.w a) (P.label a)) / P.τ ^ 2
def overflow : ℝ := (avg fun a => avg (P.work a)) / P.cap
def drift : ℝ := avg fun a => bias (P.law a)

omit [DecidableEq L] in
theorem failure_nonneg : 0 ≤ P.failure := by
  apply avg_nonneg
  intro a
  exact Finset.sum_nonneg fun l _ => mul_nonneg (P.law_pos a l) (ind_nonneg _)

/-- Finite union of the five ways probability may be lost. -/
theorem failure_bound [Nonempty L] :
    P.failure ≤ P.lowMass + P.waste + P.second + P.overflow + P.drift := by
  let bound (a : A) := ind (P.raw a < 2 * P.τ) + (P.raw a - mass (P.w a)) / P.τ +
      pair (P.w a) (P.label a) / P.τ ^ 2 + avg (P.work a) / P.cap + bias (P.law a)
  refine le_trans (b := avg bound) (avg_mono ?_) ?_
  · intro a
    apply (change_labels (P.law a) (fun l =>
      P.cap < P.work a l ∨ ¬∃ r, 0 < P.w a r ∧ P.label a r = l)).trans
    exact add_le_add_left (conditional_failure (P.w a) (P.label a) (P.work a)
      P.cap (P.raw a) P.τ (P.weight_pos a) (P.work_pos a)
      P.cap_pos (P.discard_pos a) P.scale_pos) _
  · dsimp only [bound]
    rw [avg_add, avg_add, avg_add, avg_add, avg_div, avg_div, avg_div]
    exact le_rfl

/-- Only the five analytic bounds are inputs. All finite spaces, including
the representation and label spaces, may change with the input length. -/
theorem failure_tends_to_zero {As Rs Ls : ℕ → Type}
    [∀ n, Fintype (As n)] [∀ n, Fintype (Rs n)] [∀ n, Fintype (Ls n)]
    [∀ n, Nonempty (Ls n)] [∀ n, DecidableEq (Ls n)]
    (T : ∀ n, Trial (As n) (Rs n) (Ls n))
    (h₁ : Tendsto (fun n => (T n).lowMass) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (T n).waste) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (T n).second) atTop (𝓝 0))
    (h₄ : Tendsto (fun n => (T n).overflow) atTop (𝓝 0))
    (h₅ : Tendsto (fun n => (T n).drift) atTop (𝓝 0)) :
    Tendsto (fun n => (T n).failure) atTop (𝓝 0) := by
  have H := (((h₁.add h₂).add h₃).add h₄).add h₅
  simp only [zero_add] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds H (fun n => (T n).failure_nonneg) (fun n => (T n).failure_bound)

end Trial

/-! ## Deterministic labels obtained by taking a seed modulo the label count -/

section Seed
variable [Nonempty L]

/-- A uniform seed in [0,N) induces this law on the whole label assignment.
The enumeration may be any bijection, for example mixed-radix encoding. -/
def seedLabel (index : L ≃ Fin (Fintype.card L)) {N : ℕ} (i : Fin N) : L :=
  index.symm ⟨i.val % Fintype.card L, Nat.mod_lt _ Fintype.card_pos⟩

def seedLaw (index : L ≃ Fin (Fintype.card L)) (N : ℕ) (l : L) : ℝ :=
  avg fun i : Fin N => if l = seedLabel index i then 1 else 0

theorem seedLaw_total (index : L ≃ Fin (Fintype.card L)) {N : ℕ} (hN : 0 < N) :
    ∑ l, seedLaw index N l = 1 := by
  simp only [seedLaw, avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  simp [h.ne']

theorem seedLaw_nonneg (index : L ≃ Fin (Fintype.card L)) (N : ℕ) (l : L) :
    0 ≤ seedLaw index N l := by
  apply avg_nonneg
  intro i
  split <;> norm_num

omit [DecidableEq L] in
theorem seed_remainder (index : L ≃ Fin (Fintype.card L)) {N : ℕ} {l : L} {i : Fin N}
    (h : l = seedLabel index i) : i.val % Fintype.card L = (index l).val := by
  rw [h, seedLabel, Equiv.apply_symm_apply]

theorem seed_count_le (index : L ≃ Fin (Fintype.card L)) {N k : ℕ} (l : L)
    (hN : N ≤ k * Fintype.card L) :
    (Finset.univ.filter fun i : Fin N => l = seedLabel index i).card ≤
    k := by
  refine le_trans (b := (Finset.range k).card)
    (Finset.card_le_card_of_injOn (fun i : Fin N => i.val / Fintype.card L) ?_ ?_)
    (le_of_eq (Finset.card_range _))
  · intro i _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul Fintype.card_pos).2 (lt_of_lt_of_le i.isLt hN))
  · intro i hi j hj hij
    change i.val / Fintype.card L = j.val / Fintype.card L at hij
    have hi' := seed_remainder index (Finset.mem_filter.mp hi).2
    have hj' := seed_remainder index (Finset.mem_filter.mp hj).2
    apply Fin.ext
    calc
      _ = i.val % Fintype.card L + Fintype.card L * (i.val / Fintype.card L) :=
        (Nat.mod_add_div _ _).symm
      _ = j.val % Fintype.card L + Fintype.card L * (j.val / Fintype.card L) := by
        rw [hi', hj', hij]
      _ = j.val := Nat.mod_add_div _ _

/-- Exact uniformity when the box length is an integer multiple of the
number of tuples encoded by a seed. -/
theorem seedLaw_exact (index : L ≃ Fin (Fintype.card L)) {N k : ℕ}
    (hN : 0 < N) (h : N = k * Fintype.card L) (l : L) :
    seedLaw index N l = 1 / (Fintype.card L : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have upper (u : L) : seedLaw index N u ≤ 1 / (Fintype.card L : ℝ) := by
    unfold seedLaw avg
    rw [Finset.sum_boole, Fintype.card_fin, div_le_div_iff₀ hn hl, one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (Fintype.card L) (seed_count_le index u h.le)).trans h.ge
  by_contra hne
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => upper i)
    ⟨l, Finset.mem_univ _, lt_of_le_of_ne (upper l) hne⟩
  rw [seedLaw_total index hN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  field_simp at hs
  linarith

theorem seed_count (index : L ≃ Fin (Fintype.card L)) (N : ℕ) (l : L) :
    (Finset.univ.filter fun i : Fin N => l = seedLabel index i).card ≤
    N / Fintype.card L + 1 := by
  apply seed_count_le
  rw [Nat.add_mul, one_mul]
  have h := Nat.mod_add_div N (Fintype.card L)
  have hlt : N % Fintype.card L < Fintype.card L := Nat.mod_lt _ Fintype.card_pos
  rw [Nat.mul_comm (Fintype.card L)] at h
  omega

theorem seed_bound (index : L ≃ Fin (Fintype.card L)) {N : ℕ} (hN : 0 < N) (l : L) :
    seedLaw index N l ≤ 1 / (Fintype.card L : ℝ) + 1 / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  unfold seedLaw avg
  rw [Finset.sum_boole, Fintype.card_fin]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (seed_count index N l)) hn.le) ?_
  have h : ((N / Fintype.card L : ℕ) : ℝ) * (Fintype.card L : ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (Fintype.card L)
  rw [Nat.cast_add, Nat.cast_one, add_div]
  exact add_le_add_left ((div_le_div_iff₀ hn hl).2 (by simpa using h)) _

theorem seed_bias (index : L ≃ Fin (Fintype.card L)) {N : ℕ} (hN : 0 < N) :
    bias (seedLaw index N) ≤ Fintype.card L / (N : ℝ) := by
  refine le_trans (b := ∑ _l : L, 1 / (N : ℝ)) (Finset.sum_le_sum ?_) ?_
  · intro l _
    exact max_le (by linarith [seed_bound index hN l]) (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
end Seed

/-- Take independent seed coordinates, each responsible for its own
possibly different finite alphabet. For example, take J = Fin 6 and
let each B j be a product of the free labels assigned to coordinate j.
Any fixed bijection from all those alphabets to the balanced arrays
then gives an exactly uniform whole array. -/
theorem seedBox_exact {J : Type} [Fintype J] [DecidableEq J]
    {B : J → Type} [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)] [∀ j, DecidableEq (B j)]
    (index : ∀ j, B j ≃ Fin (Fintype.card (B j)))
    (e : L ≃ (∀ j, B j)) {N k : J → ℕ} (hN : ∀ j, 0 < N j)
    (h : ∀ j, N j = k j * Fintype.card (B j)) (l : L) :
    avg (fun i : (∀ j, Fin (N j)) =>
      if l = e.symm (fun j => seedLabel (index j) (i j)) then (1:ℝ) else 0) =
      1 / (Fintype.card L : ℝ) := by
  calc
    _ = ∏ j, seedLaw (index j) (N j) ((e l) j) := by
      unfold seedLaw avg
      rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod,
          Fintype.prod_sum (fun j i => if (e l) j = seedLabel (index j) (N := N j) i
            then (1:ℝ) else 0)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.prod_ite_zero, Finset.prod_const_one]
      simp only [Equiv.eq_symm_apply, funext_iff]
    _ = _ := by
      simp_rw [fun j => seedLaw_exact (index j) (hN j) (h j)]
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Fintype.card_congr e,
        Fintype.card_pi, Nat.cast_prod]

/-! ## Counting balanced label arrays and proper-subtree outputs -/

section Labels

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]

/-- At each level, the labels sum to zero. -/
abbrev Balanced (I G : Type) [Fintype I] [AddCommGroup G] :=
  {f : I → G // ∑ i, f i = 0}

/-- Omit any chosen coordinate and recover it by a negative sum. -/
def freeLabels (anchor : I) : Balanced I G ≃ ({ i : I // i ≠ anchor } → G) where
  toFun f i := f.val i.val
  invFun u :=
    let v : I → G := fun i => if h : i ≠ anchor then u ⟨i,h⟩ else 0
    ⟨fun i => if i = anchor then -(∑ j ∈ Finset.univ.erase anchor, v j) else v i, by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ anchor), ite_eq_left rfl]
      have hsum : (∑ i ∈ Finset.univ.erase anchor,
         if i = anchor then -(∑ j ∈ Finset.univ.erase anchor, v j) else v i) =
         ∑ i ∈ Finset.univ.erase anchor, v i :=
        Finset.sum_congr rfl fun _ hi => ite_eq_right (Finset.mem_erase.mp hi).1
      rw [hsum, neg_add_cancel]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp
    by_cases h : i = anchor
    · subst i
      simp only [↓reduceIte]
      have hs := f.property
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ anchor)] at hs
      rw [eq_neg_of_add_eq_zero_left hs]
      congr 1
      exact Finset.sum_congr rfl fun _ hi => dite_eq_left (Finset.mem_erase.mp hi).1
    · simp [h]
  right_inv u := by
    funext i
    simp [i.property]

variable [Fintype G] [DecidableEq G]

theorem balanced_count (anchor : I) :
    Fintype.card (Balanced I G) = Fintype.card G ^ (Fintype.card I - 1) := by
  rw [Fintype.card_congr (freeLabels (G:=G) anchor), Fintype.card_fun,
    Fintype.card_subtype_compl (fun i => i = anchor), Fintype.card_subtype_eq]

/-- Any proper observation has some unused anchor. The first projection
is exactly the observed tuple, the second is arbitrary unused randomness. -/
def project (anchor : I) (S : {i : I // i ≠ anchor} → Prop) [DecidablePred S] :
    Balanced I G ≃ (({i // S i} → G) × ({i // ¬S i} → G)) :=
  (freeLabels anchor).trans (Equiv.piEquivPiSubtypeProd S (fun _ => G))

/-- Combine independent levels, grouping the observed labels together. -/
def levels {X Y S T U V : Type} (e : X ≃ S × T) (f : Y ≃ U × V) :
    X × Y ≃ (S × U) × (T × V) :=
  (e.prodCongr f).trans (Equiv.prodProdProdComm _ _ _ _)

omit [DecidableEq L] in
/-- Each candidate stipulates all labels in the observed subarray. Under
uniform full labels the expected number of matches equals the raw count
divided by the observed array's cardinality. The candidate type can contain
repeated sums, and no independence between candidates is needed. -/
theorem expected_matches {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Z]
    [DecidableEq Y] (e : L ≃ Y × Z) (target : R → Y) :
    avg (fun l : L => ∑ r : R, if (e l).1 = target r then (1:ℝ) else 0) =
    (Fintype.card R : ℝ) / Fintype.card Y := by
  have hz : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hl (r : R) : (∑ l : L, if (e l).1 = target r then (1:ℝ) else 0) =
      (Fintype.card Z : ℝ) := by
    rw [Fintype.sum_equiv e _ (fun yz => if yz.1 = target r then (1:ℝ) else 0)
          (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp
  unfold avg
  rw [Finset.sum_comm]
  simp_rw [hl]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_div_mul_right _ _ hz]

theorem marginal_count (anchor : I) (S : {i : I // i ≠ anchor} → Prop)
    [DecidablePred S] (target : R → ({i // S i} → G)) :
    avg (fun l : Balanced I G => ∑ r : R,
      if (project anchor S l).1 = target r then (1:ℝ) else 0) =
    (Fintype.card R : ℝ) / (Fintype.card G : ℝ) ^ Fintype.card {i // S i} := by
  rw [expected_matches (project anchor S) target, Fintype.card_fun, Nat.cast_pow]

end Labels

namespace Trial

omit [DecidableEq L] in
theorem drift_zero (P : Trial A R L) (h : ∀ a l, P.law a l = 1 / (Fintype.card L : ℝ)) :
    P.drift = 0 := by
  simp [drift, avg, bias, h]

/-- With exact uniformity four analytic estimates suffice. -/
theorem exact_failure_tends_to_zero {As Rs Ls : ℕ → Type}
    [∀ n, Fintype (As n)] [∀ n, Fintype (Rs n)] [∀ n, Fintype (Ls n)]
    [∀ n, Nonempty (Ls n)] [∀ n, DecidableEq (Ls n)]
    (T : ∀ n, Trial (As n) (Rs n) (Ls n))
    (h : ∀ n a l, (T n).law a l = 1 / (Fintype.card (Ls n) : ℝ))
    (h₁ : Tendsto (fun n => (T n).lowMass) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (T n).waste) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (T n).second) atTop (𝓝 0))
    (h₄ : Tendsto (fun n => (T n).overflow) atTop (𝓝 0)) :
    Tendsto (fun n => (T n).failure) atTop (𝓝 0) := by
  apply failure_tends_to_zero T h₁ h₂ h₃ h₄
  simp_rw [fun n => (T n).drift_zero (h n)]
  exact tendsto_const_nhds

end Trial

#print axioms kept_mean
#print axioms conditional_variance
#print axioms conditional_failure
#print axioms Trial.failure_bound
#print axioms Trial.failure_tends_to_zero
#print axioms Trial.exact_failure_tends_to_zero
#print axioms seed_bias
#print axioms seedLaw_exact
#print axioms seedBox_exact
#print axioms balanced_count
#print axioms expected_matches
#print axioms marginal_count

end
end PESS.ClassicalSurvival
