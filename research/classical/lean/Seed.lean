import Variance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Six reserved weights suffice for the four balanced levels

The 26 free labels in level order have radices a (15 copies), b (7),
c (3) and d (1). From the least significant digit up, the six weights
supply the groups aaaaa, aaaaa, aaaaa, bbbbb, bbccc and d. Every
statement below holds for arbitrary positive moduli, including 1.
-/

namespace PESS.ClassicalSurvival.SixSeed
noncomputable section

/-- Drop the last label in a balanced level, retaining the others in order. -/
def digits (n p : ℕ) [NeZero p] :
    Balanced (Fin (n + 1)) (Fin p) ≃ (Fin n → Fin p) :=
  (freeLabels (Fin.last n)).trans
    (Equiv.arrowCongr (finSuccAboveEquiv (Fin.last n)).symm (Equiv.refl _))

theorem digits_apply {n p : ℕ} [NeZero p]
    (x : Balanced (Fin (n + 1)) (Fin p)) (i : Fin n) :
    digits n p x i = x.val i.castSucc := by
  change x.val ((Fin.last n).succAbove i) = _
  rw [Fin.succAbove_last_apply]

/-- The first three groups come from the bottom level. -/
def rows (a : ℕ) :
    (Fin 15 → Fin a) ≃ Fin (a^5) × Fin (a^5) × Fin (a^5) :=
  (Fin.appendEquiv 5 10).symm.trans
    (finFunctionFinEquiv.prodCongr ((Fin.appendEquiv 5 5).symm.trans
      (finFunctionFinEquiv.prodCongr finFunctionFinEquiv)))

/-- The fifth group has two base-b digits below three base-c digits. -/
def mixed (b c : ℕ) :
    (Fin 2 → Fin b) × (Fin 3 → Fin c) ≃ Fin (c^3 * b^2) :=
  (Equiv.prodComm _ _).trans
    ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv)

theorem mixed_value (b c : ℕ) (u : Fin 2 → Fin b) (v : Fin 3 → Fin c) :
    (mixed b c (u,v)).val =
      (∑ i, (u i).val * b ^ i.val) + b^2 * (∑ i, (v i).val * c ^ i.val) := rfl

/-- Split the seven digits of level 1 after the fifth, then pack the
remaining two with level 2. Level 3 needs one digit. -/
def upper (b c d : ℕ) :
    (Fin 7 → Fin b) × (Fin 3 → Fin c) × (Fin 1 → Fin d) ≃
      Fin (b^5) × Fin (c^3 * b^2) × Fin d :=
  (((Fin.appendEquiv 5 2).symm.prodCongr (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).trans
      (finFunctionFinEquiv.prodCongr (((Equiv.prodAssoc _ _ _).symm).trans
        ((mixed b c).prodCongr (Equiv.funUnique (Fin 1) (Fin d)))))

abbrev Offsets (a b c d : ℕ) :=
  (Fin (a^5) × Fin (a^5) × Fin (a^5)) × Fin (b^5) × Fin (c^3 * b^2) × Fin d

abbrev Weights := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ

abbrev Labels (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] :=
  Balanced (Fin 16) (Fin a) × Balanced (Fin 8) (Fin b) ×
    Balanced (Fin 4) (Fin c) × Balanced (Fin 2) (Fin d)

variable (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d]

/-- A concrete bijection. The inverse extracts digits by division and
remainder and completes the four levels by negative sums. -/
def pack : Labels a b c d ≃ Offsets a b c d :=
  ((digits 15 a).trans (rows a)).prodCongr
    (((digits 7 b).prodCongr ((digits 3 c).prodCongr (digits 1 d))).trans (upper b c d))

theorem card_labels :
    Fintype.card (Labels a b c d) = a^15 * b^7 * c^3 * d := by
  rw [Fintype.card_congr (pack a b c d)]
  simp only [Offsets, Fintype.card_prod, Fintype.card_fin]
  ring


/-- In one coordinate, box q contains exactly the integers pq+1 to pq+p. -/
def entry {p : ℕ} (q : ℕ) (u : Fin p) : ℕ := u.val + p*q + 1

def residue (p : ℕ) [NeZero p] (x : ℕ) : Fin p :=
  ⟨(x - 1) % p, Nat.mod_lt _ (NeZero.pos _)⟩

@[simp] theorem residue_entry {p : ℕ} [NeZero p] (q : ℕ) (u : Fin p) :
    residue p (entry q u) = u := by
  apply Fin.ext
  simp only [entry, residue, Nat.add_sub_cancel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

theorem entry_range {p : ℕ} (q : ℕ) (u : Fin p) :
    p*q < entry q u ∧ entry q u ≤ p*q + p := by
  unfold entry
  omega

theorem entry_covers {p : ℕ} [NeZero p] {x : ℕ} (h : 0 < x) :
    entry ((x-1)/p) (residue p x) = x := by
  unfold entry residue
  simp only [Nat.mod_add_div]
  omega

theorem entry_unique {p : ℕ} [NeZero p] (q : ℕ) (u : Fin p) :
    (entry q u - 1) / p = q := by
  simp only [entry, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (NeZero.pos p),
    Nat.div_eq_of_lt u.isLt, zero_add]

/-- The box indices are counting parameters only. -/
def atBox (q : Weights) (u : Offsets a b c d) : Weights :=
  ((entry q.1.1 u.1.1, entry q.1.2.1 u.1.2.1, entry q.1.2.2 u.1.2.2),
    entry q.2.1 u.2.1, entry q.2.2.1 u.2.2.1, entry q.2.2.2 u.2.2.2)

/-- The deterministic algorithm uses only the six raw weights. -/
def decode (x : Weights) : Labels a b c d :=
  (pack a b c d).symm
    ((residue _ x.1.1, residue _ x.1.2.1, residue _ x.1.2.2),
      residue _ x.2.1, residue _ x.2.2.1, residue _ x.2.2.2)

theorem decode_box (q : Weights) (u : Offsets a b c d) :
    decode a b c d (atBox a b c d q u) = (pack a b c d).symm u := by
  simp only [decode, atBox, residue_entry]

theorem uniform (q : Weights) (f : Labels a b c d → ℝ) :
    avg (fun u => f (decode a b c d (atBox a b c d q u))) = avg f := by
  let e := (pack a b c d).symm
  unfold avg
  rw [Fintype.sum_equiv e _ f (fun u => congrArg f (decode_box a b c d q u)),
    Fintype.card_congr e]

theorem point_probability (q : Weights) (l : Labels a b c d) :
    avg (fun u => if decode a b c d (atBox a b c d q u) = l then (1:ℝ) else 0) =
      1 / (((a^15 * b^7 * c^3 * d : ℕ) : ℝ)) := by
  rw [uniform a b c d q (fun y => if y = l then (1:ℝ) else 0), avg, card_labels]
  simp

/-- On every full box the joint expectation of any statistic of the
prefix and decoded labels is the iterated uniform expectation. This
applies in particular to the indicator of capped search failure. -/
theorem independent {A : Type} [Fintype A] (q : Weights) (f : A → Labels a b c d → ℝ) :
    avg (fun x : A × Offsets a b c d =>
      f x.1 (decode a b c d (atBox a b c d q x.2))) = avg (fun x => avg (f x)) := by
  have h (x : A) := uniform a b c d q (f x)
  simp_rw [← h]
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card A : ℝ), ← div_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

open Classical in
/-- The probability of failure for deterministic labels on a full box
satisfies the same four-term bound as the ideal trial. The trial's own
label law is irrelevant here. -/
theorem deterministic_bound {A R : Type} [Fintype A] [Fintype R]
    (q : Weights) (T : Trial A R (Labels a b c d)) :
    avg (fun x : A × Offsets a b c d =>
      miss (T.w x.1) (T.label x.1) (T.work x.1) T.cap
        (decode a b c d (atBox a b c d q x.2))) ≤
      T.lowMass + T.waste + T.second + T.overflow := by
  let _ : Nonempty (Labels a b c d) := ⟨(pack a b c d).symm default⟩
  rw [independent a b c d q (fun x : A => miss (T.w x) (T.label x) (T.work x) T.cap)]
  refine (avg_mono (fun x : A => conditional_failure (T.w x) (T.label x) (T.work x)
    T.cap (T.raw x) T.τ (T.weight_pos x) (T.work_pos x) T.cap_pos (T.discard_pos x)
    T.scale_pos)).trans ?_
  rw [avg_add, avg_add, avg_add, avg_div, avg_div, avg_div]
  exact le_rfl

open Classical in
/-- The version used on boxes meeting the legal region. The low-mass
prefixes are handled after counting legal lists, so they contribute
nothing to this event even if an entire box consists of such prefixes. -/
theorem high_mass_bound {A R : Type} [Fintype A] [Fintype R]
    (q : Weights) (T : Trial A R (Labels a b c d)) :
    avg (fun x : A × Offsets a b c d =>
      ind (2 * T.τ ≤ T.raw x.1) *
        miss (T.w x.1) (T.label x.1) (T.work x.1) T.cap
          (decode a b c d (atBox a b c d q x.2))) ≤
      T.waste + T.second + T.overflow := by
  let _ : Nonempty (Labels a b c d) := ⟨(pack a b c d).symm default⟩
  rw [independent a b c d q (fun (x : A) l => ind (2 * T.τ ≤ T.raw x) *
    miss (T.w x) (T.label x) (T.work x) T.cap l)]
  let bound (x : A) := (T.raw x - mass (T.w x)) / T.τ +
    pair (T.w x) (T.label x) / T.τ ^ 2 + avg (T.work x) / T.cap
  refine le_trans (b := avg bound) (avg_mono ?_) ?_
  · intro x
    by_cases h : 2 * T.τ ≤ T.raw x
    · simp only [ind_true h, one_mul]
      have hx := conditional_failure (T.w x) (T.label x) (T.work x) T.cap
        (T.raw x) T.τ (T.weight_pos x) (T.work_pos x) T.cap_pos (T.discard_pos x) T.scale_pos
      rw [ind_false (not_lt.mpr h), zero_add] at hx
      exact hx
    · simp only [ind_false h, zero_mul, avg_const]
      unfold bound
      rw [← conditional_variance]
      exact add_nonneg (add_nonneg
        (div_nonneg (sub_nonneg.mpr (T.discard_pos x)) T.scale_pos.le)
        (div_nonneg (avg_nonneg fun _ => sq_nonneg _) (sq_nonneg _)))
        (div_nonneg (avg_nonneg (T.work_pos x)) T.cap_pos.le)
  · dsimp only [bound]
    rw [avg_add, avg_add, avg_div, avg_div, avg_div]
    exact le_rfl

open Filter Topology
open Classical in
/-- Uniform deterministic decoding leaves just three analytic estimates
on a sequence of boxes. The moduli, box indices, prefix samples and
candidate spaces may all vary. -/
theorem high_mass_tends_to_zero {A R : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (R n)]
    {p₀ p₁ p₂ p₃ : ℕ → ℕ} [∀ n, NeZero (p₀ n)] [∀ n, NeZero (p₁ n)]
    [∀ n, NeZero (p₂ n)] [∀ n, NeZero (p₃ n)]
    (q : ℕ → Weights) (T : ∀ n, Trial (A n) (R n) (Labels (p₀ n) (p₁ n) (p₂ n) (p₃ n)))
    (hw : Tendsto (fun n => (T n).waste) atTop (𝓝 0))
    (hs : Tendsto (fun n => (T n).second) atTop (𝓝 0))
    (ho : Tendsto (fun n => (T n).overflow) atTop (𝓝 0)) :
    Tendsto (fun n => avg (fun x : A n × Offsets (p₀ n) (p₁ n) (p₂ n) (p₃ n) =>
      ind (2 * (T n).τ ≤ (T n).raw x.1) *
        miss ((T n).w x.1) ((T n).label x.1) ((T n).work x.1) (T n).cap
          (decode _ _ _ _ (atBox (p₀ n) (p₁ n) (p₂ n) (p₃ n) (q n) x.2)))) atTop (𝓝 0) := by
  have H := (hw.add hs).add ho
  simp only [zero_add] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun _ => avg_nonneg fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
    (fun n => high_mass_bound _ _ _ _ (q n) (T n))

set_option pp.fullNames true
#print axioms digits_apply
#print axioms mixed_value
#print axioms pack
#print axioms card_labels
#print axioms entry_range
#print axioms entry_covers
#print axioms entry_unique
#print axioms decode_box
#print axioms uniform
#print axioms point_probability
#print axioms independent
#print axioms deterministic_bound
#print axioms high_mass_bound
#print axioms high_mass_tends_to_zero

end
end PESS.ClassicalSurvival.SixSeed
