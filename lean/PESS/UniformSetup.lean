import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Finite-state core of clean uniform-subset setup

The insertion step is an explicit equivalence: a k-set together with an
unselected index corresponds to a (k+1)-set together with a selected index.
This file proves that equivalence, the exact branching/amplitude identity,
and normalized complex-state regrouping in one fixed ambient basis. The
permutation is explicitly proved invertible, linear and inner-product
preserving. The final controlled-cleanup theorem is conditional on a supplied
linear sampler. Noncomputable square roots specify amplitudes only. These
results do not construct a polynomial-size rank/select sampler, a gate
synthesis algorithm, or an asymptotic QRAQM implementation bound.
-/
namespace PESS.UniformSetup

open Finset

variable {α : Type*} [DecidableEq α]

/-- A set before insertion, together with its new index. -/
def Before (α : Type*) [DecidableEq α] (k : ℕ) :=
  {p : Finset α × α // p.1.card = k ∧ p.2 ∉ p.1}

/-- A set after insertion, together with the retained index. -/
def After (α : Type*) [DecidableEq α] (k : ℕ) :=
  {p : Finset α × α // p.1.card = k + 1 ∧ p.2 ∈ p.1}

/-- Inserting the retained index and erasing it are literal inverses. -/
def insertionEquiv (k : ℕ) : Before α k ≃ After α k where
  toFun p := ⟨(insert p.val.2 p.val.1, p.val.2), by
    constructor
    · rw [Finset.card_insert_of_not_mem p.property.2, p.property.1]
    · exact Finset.mem_insert_self _ _⟩
  invFun p := ⟨(p.val.1.erase p.val.2, p.val.2), by
    constructor
    · rw [Finset.card_erase_of_mem p.property.2, p.property.1]
      omega
    · exact Finset.not_mem_erase _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Finset.erase_insert p.property.2
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Finset.insert_erase p.property.2
    · rfl

@[simp] theorem insertionEquiv_set (k : ℕ) (p : Before α k) :
    (insertionEquiv k p).val.1 = insert p.val.2 p.val.1 := rfl

@[simp] theorem insertionEquiv_retained_index (k : ℕ) (p : Before α k) :
    (insertionEquiv k p).val.2 = p.val.2 := rfl

@[simp] theorem insertionEquiv_inverse_set (k : ℕ) (p : After α k) :
    ((insertionEquiv k).symm p).val.1 = p.val.1.erase p.val.2 := rfl

/-- Every output pair has exactly one predecessor; an insertion order is not
an additional datum in this reindexing. -/
theorem unique_predecessor (k : ℕ) (p : After α k) :
    ∃! q : Before α k, insertionEquiv k q = p := by
  exact ⟨(insertionEquiv k).symm p, (insertionEquiv k).apply_symm_apply p,
    fun q hq => (insertionEquiv k).injective
      (hq.trans ((insertionEquiv k).apply_symm_apply p).symm)⟩

/-- The incidence-counting identity used to regroup the state. -/
theorem branching_count (B k : ℕ) :
    B.choose k * (B - k) = B.choose (k + 1) * (k + 1) :=
  (Nat.choose_succ_right_eq B k).symm

section Cardinalities
variable [Fintype α]

def Level (α : Type*) [DecidableEq α] (k : ℕ) := {S : Finset α // S.card = k}

instance (k : ℕ) : Fintype (Level α k) := inferInstanceAs
  (Fintype {S : Finset α // S.card = k})

instance (k : ℕ) : Fintype (Before α k) := inferInstanceAs
  (Fintype {p : Finset α × α // p.1.card = k ∧ p.2 ∉ p.1})

instance (k : ℕ) : Fintype (After α k) := inferInstanceAs
  (Fintype {p : Finset α × α // p.1.card = k + 1 ∧ p.2 ∈ p.1})

def levelEquiv (k : ℕ) : Level α k ≃ ↥((Finset.univ : Finset α).powersetCard k) where
  toFun S := ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
  invFun S := ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_level (k : ℕ) : Fintype.card (Level α k) = (Fintype.card α).choose k := by
  rw [Fintype.card_congr (levelEquiv (α := α) k)]
  simp

def afterSigmaEquiv (k : ℕ) : After α k ≃
    Σ T : Level α (k + 1), {y : α // y ∈ T.val} where
  toFun p := ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩⟩
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_after (k : ℕ) :
    Fintype.card (After α k) = (Fintype.card α).choose (k + 1) * (k + 1) := by
  rw [Fintype.card_congr (afterSigmaEquiv (α := α) k), Fintype.card_sigma]
  have hc : ∀ T : Level α (k + 1), Fintype.card {y : α // y ∈ T.val} = k + 1 := by
    intro T
    rw [Fintype.card_coe]
    exact T.property
  simp_rw [hc]
  simp [card_level]

theorem card_before (k : ℕ) :
    Fintype.card (Before α k) = (Fintype.card α).choose k * (Fintype.card α - k) := by
  rw [Fintype.card_congr (insertionEquiv (α := α) k), card_after]
  exact (branching_count (Fintype.card α) k).symm

end Cardinalities

def toggle (S : Finset α) (y : α) : Finset α :=
  if y ∈ S then S.erase y else insert y S

theorem toggle_involutive (S : Finset α) (y : α) :
    toggle (toggle S y) y = S := by
  by_cases h : y ∈ S
  · simp [toggle, h]
  · simp [toggle, h]

def toggleEquiv : (Finset α × α) ≃ (Finset α × α) where
  toFun p := (toggle p.1 p.2, p.2)
  invFun p := (toggle p.1 p.2, p.2)
  left_inv p := by simp [toggle_involutive]
  right_inv p := by simp [toggle_involutive]

theorem toggleEquiv_extends_insertion (k : ℕ) (p : Before α k) :
    toggleEquiv p.val = (insertionEquiv k p).val := by
  simp [toggleEquiv, toggle, p.property.2, insertionEquiv]

theorem toggle_before_iff_after (k : ℕ) (S : Finset α) (y : α) :
    ((toggle S y).card = k ∧ y ∉ toggle S y) ↔ (S.card = k + 1 ∧ y ∈ S) := by
  by_cases h : y ∈ S
  · have hp : 0 < S.card := Finset.card_pos.mpr ⟨y, h⟩
    simp only [toggle, h, if_true, Finset.card_erase_of_mem h,
      Finset.not_mem_erase, not_false_eq_true, and_true]
    omega
  · simp [toggle, h]

/-- Uniform-state amplitude. It is positive for d > 0 and zero for d = 0. -/
noncomputable def uniformAmplitude (d : ℕ) : ℝ := (Real.sqrt (d : ℝ))⁻¹

/-- Preparing a uniform k-set and then a uniform complement index gives the
same amplitude as a uniform (k+1)-set and a uniform selected index. -/
theorem branching_amplitude (B k : ℕ) :
    uniformAmplitude (B.choose k) * uniformAmplitude (B - k) =
    uniformAmplitude (B.choose (k + 1)) * uniformAmplitude (k + 1) := by
  unfold uniformAmplitude
  rw [← mul_inv, ← mul_inv]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 2
  exact_mod_cast branching_count B k

/-- The identity holds for complex amplitudes without changing their phase. -/
theorem branching_amplitude_complex (B k : ℕ) :
    (uniformAmplitude (B.choose k) : ℂ) * (uniformAmplitude (B - k) : ℂ) =
    (uniformAmplitude (B.choose (k + 1)) : ℂ) *
      (uniformAmplitude (k + 1) : ℂ) := by
  exact_mod_cast branching_amplitude B k

/-- Squared uniform amplitude; the equality also covers the empty case. -/
theorem uniformAmplitude_square (d : ℕ) :
    uniformAmplitude d ^ 2 = (d : ℝ)⁻¹ := by
  unfold uniformAmplitude
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Transport amplitudes along a bijection of basis labels. -/
def reindexState {X Y : Type*} (e : X ≃ Y) (ψ : X → ℂ) : Y → ℂ :=
  fun y => ψ (e.symm y)

/-- Reindexing is invertible, so this finite-state step loses no information. -/
theorem reindexState_inverse {X Y : Type*} (e : X ≃ Y) (ψ : X → ℂ) :
    reindexState e.symm (reindexState e ψ) = ψ := by
  funext x
  simp [reindexState]

def stateInner {X : Type*} [Fintype X] (ψ φ : X → ℂ) : ℂ :=
  ∑ x, star (ψ x) * φ x

theorem reindexState_add {X Y : Type*} (e : X ≃ Y) (ψ φ : X → ℂ) :
    reindexState e (ψ + φ) = reindexState e ψ + reindexState e φ := rfl

theorem reindexState_smul {X Y : Type*} (e : X ≃ Y) (c : ℂ) (ψ : X → ℂ) :
    reindexState e (c • ψ) = c • reindexState e ψ := rfl

theorem reindexState_preserves_inner {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (ψ φ : X → ℂ) :
    stateInner (reindexState e ψ) (reindexState e φ) = stateInner ψ φ := by
  exact e.symm.sum_comp (fun x => star (ψ x) * φ x)

def normSquared {X : Type*} [Fintype X] (ψ : X → ℂ) : ℝ :=
  ∑ x, Complex.normSq (ψ x)

theorem reindexState_preserves_norm {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (ψ : X → ℂ) :
    normSquared (reindexState e ψ) = normSquared ψ := by
  exact e.symm.sum_comp (fun x => Complex.normSq (ψ x))

theorem normSquared_indicator {X : Type*} [Fintype X]
    (p : X → Prop) [DecidablePred p] (c : ℂ) :
    normSquared (fun x => if p x then c else 0) =
      (Fintype.card {x // p x} : ℝ) * Complex.normSq c := by
  simp [normSquared, apply_ite, Finset.sum_ite, Fintype.card_subtype]


/-- Exact pointwise state regrouping at the insertion step. On every output
incidence pair, the retained-index amplitude factors as a uniform member
amplitude times the amplitude of the next uniform subset level. -/
theorem insertion_state_factors (B k : ℕ) :
    reindexState (insertionEquiv (α := Fin B) k)
      (fun _ => (uniformAmplitude (B.choose k) : ℂ) *
        (uniformAmplitude (B - k) : ℂ)) =
    (fun _ : After (Fin B) k =>
      (uniformAmplitude (B.choose (k + 1)) : ℂ) *
        (uniformAmplitude (k + 1) : ℂ)) := by
  funext p
  exact branching_amplitude_complex B k

/-- A uniform state's amplitude respects products of cardinalities. -/
theorem uniformAmplitude_mul (a b : ℕ) :
    uniformAmplitude (a * b) = uniformAmplitude a * uniformAmplitude b := by
  unfold uniformAmplitude
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]

/-- Complex state with equal positive amplitude on every basis label. -/
noncomputable def uniformState (X : Type*) [Fintype X] : X → ℂ :=
  fun _ => (uniformAmplitude (Fintype.card X) : ℂ)

/-- The uniform state has norm one exactly in the nonempty case needed here. -/
theorem uniformState_normalized (X : Type*) [Fintype X] [Nonempty X] :
    normSquared (uniformState X) = 1 := by
  unfold normSquared uniformState
  simp only [Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← sq, uniformAmplitude_square]
  apply mul_inv_cancel₀
  exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty X)).ne'

/-- Every finite basis permutation transports the uniform state exactly. -/
theorem reindexState_uniform {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) :
    reindexState e (uniformState X) = uniformState Y := by
  funext y
  simp only [reindexState, uniformState, Fintype.card_congr e]

/-- Actual before-insertion state: uniform subset followed by uniform complement. -/
theorem uniform_before_amplitude (B k : ℕ) :
    uniformState (Before (Fin B) k) =
      (fun _ => (uniformAmplitude (B.choose k) : ℂ) *
        (uniformAmplitude (B - k) : ℂ)) := by
  funext p
  simp only [uniformState, card_before, Fintype.card_fin, uniformAmplitude_mul,
    Complex.ofReal_mul]

/-- Actual after-insertion state: uniform next subset followed by uniform member. -/
theorem uniform_after_amplitude (B k : ℕ) :
    uniformState (After (Fin B) k) =
      (fun _ => (uniformAmplitude (B.choose (k + 1)) : ℂ) *
        (uniformAmplitude (k + 1) : ℂ)) := by
  funext p
  simp only [uniformState, card_after, Fintype.card_fin, uniformAmplitude_mul,
    Complex.ofReal_mul]

/-- The insertion step is a norm-preserving basis permutation and maps the
normalized before-incidence state to the factorized after-incidence state.
The final inverse member-preparation circuit is a separate implementation
obligation, not an assumption hidden inside this statement. -/
theorem normalized_insertion_step (B k : ℕ) (hk : k < B) :
    let ψ := uniformState (Before (Fin B) k)
    normSquared ψ = 1 ∧
    reindexState (insertionEquiv k) ψ =
      (fun _ : After (Fin B) k =>
        (uniformAmplitude (B.choose (k + 1)) : ℂ) *
          (uniformAmplitude (k + 1) : ℂ)) ∧
    normSquared (reindexState (insertionEquiv k) ψ) = 1 := by
  have hp : 0 < Fintype.card (Before (Fin B) k) := by
    rw [card_before, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hk.le) (Nat.sub_pos_of_lt hk)
  letI : Nonempty (Before (Fin B) k) := Fintype.card_pos_iff.mp hp
  dsimp only
  refine ⟨uniformState_normalized _, ?_, ?_⟩
  · rw [reindexState_uniform, uniform_after_amplitude]
  · rw [reindexState_preserves_norm]
    exact uniformState_normalized _

/-- The same insertion reindexing extends to a permutation on the single
fixed ambient basis of all set/index pairs. This is an actual finite-state
unitary (inner-product preservation was proved above), including basis
states outside the promised incidence level. -/
theorem ambient_insertion_state (k : ℕ) (c : ℂ) :
    reindexState (toggleEquiv (α := α))
      (fun p => if p.1.card = k ∧ p.2 ∉ p.1 then c else 0) =
      (fun p => if p.1.card = k + 1 ∧ p.2 ∈ p.1 then c else 0) := by
  funext p
  change (if (toggle p.1 p.2).card = k ∧ p.2 ∉ toggle p.1 p.2 then c else 0) = _
  simp only [toggle_before_iff_after]

/-- Pointwise factorization in the fixed ambient Hilbert-space basis. -/
theorem ambient_insertion_factors (B k : ℕ) :
    reindexState (toggleEquiv (α := Fin B))
      (fun p => if p.1.card = k ∧ p.2 ∉ p.1 then
        (uniformAmplitude (B.choose k) : ℂ) *
          (uniformAmplitude (B - k) : ℂ) else 0) =
      (fun p => if p.1.card = k + 1 ∧ p.2 ∈ p.1 then
        (uniformAmplitude (B.choose (k + 1)) : ℂ) *
          (uniformAmplitude (k + 1) : ℂ) else 0) := by
  rw [ambient_insertion_state, branching_amplitude_complex]

/-- The full ambient input state is normalized, including its zero amplitudes
on all invalid input basis labels. -/
theorem ambient_before_normalized (B k : ℕ) (hk : k < B) :
    normSquared (fun p : Finset (Fin B) × Fin B =>
      if p.1.card = k ∧ p.2 ∉ p.1 then
        (uniformAmplitude (B.choose k) : ℂ) *
          (uniformAmplitude (B - k) : ℂ) else 0) = 1 := by
  have hc : 0 < Fintype.card (Before (Fin B) k) := by
    rw [card_before, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hk.le) (Nat.sub_pos_of_lt hk)
  have ha : (uniformAmplitude (B.choose k) : ℂ) *
      (uniformAmplitude (B - k) : ℂ) =
      (uniformAmplitude (Fintype.card (Before (Fin B) k)) : ℂ) := by
    simp only [card_before, Fintype.card_fin, uniformAmplitude_mul, Complex.ofReal_mul]
  rw [normSquared_indicator, ha, Complex.normSq_ofReal, ← sq, uniformAmplitude_square]
  change (Fintype.card (Before (Fin B) k) : ℝ) *
    (Fintype.card (Before (Fin B) k) : ℝ)⁻¹ = 1
  apply mul_inv_cancel₀
  exact_mod_cast hc.ne'

/-- The regrouped, factorized output state is normalized in the same ambient
basis, by the explicitly proved unitary basis permutation. -/
theorem ambient_after_normalized (B k : ℕ) (hk : k < B) :
    normSquared (fun p : Finset (Fin B) × Fin B =>
      if p.1.card = k + 1 ∧ p.2 ∈ p.1 then
        (uniformAmplitude (B.choose (k + 1)) : ℂ) *
          (uniformAmplitude (k + 1) : ℂ) else 0) = 1 := by
  rw [← ambient_insertion_factors, reindexState_preserves_norm]
  exact ambient_before_normalized B k hk

/-- Conditional cleanup interface: once a clean linear sampler V_t is
provided, applying its inverse removes its prepared index state without
changing the outer amplitudes. The existence, unitarity and implementation
cost of a suitable sampler are not asserted by this interface theorem. -/
theorem controlled_inverse_cleanup {T R : Type*}
    (zero : R → ℂ) (member : T → R → ℂ)
    (V : T → ((R → ℂ) ≃ₗ[ℂ] (R → ℂ)))
    (hprepare : ∀ t, V t zero = member t) (a : T → ℂ) :
    (fun t => (V t).symm (a t • member t)) =
      (fun t => a t • zero) := by
  funext t
  rw [← hprepare t, map_smul, LinearEquiv.symm_apply_apply]

/-- Concrete zero-register cleanup for the member state occurring after
insertion. This is explicitly conditional on the supplied clean sampler. -/
theorem controlled_member_cleanup [Fintype α] (k : ℕ) (zeroIndex : α)
    (V : Level α (k + 1) → ((α → ℂ) ≃ₗ[ℂ] (α → ℂ)))
    (hprepare : ∀ T, V T (fun y => if y = zeroIndex then 1 else 0) =
      (fun y => if y ∈ T.val then (uniformAmplitude (k + 1) : ℂ) else 0))
    (a : ℂ) :
    (fun T => (V T).symm (fun y => if y ∈ T.val then
      a * (uniformAmplitude (k + 1) : ℂ) else 0)) =
    (fun _T y => if y = zeroIndex then a else 0) := by
  have h := controlled_inverse_cleanup
    (fun y => if y = zeroIndex then 1 else 0)
    (fun T : Level α (k + 1) => fun y =>
      if y ∈ T.val then (uniformAmplitude (k + 1) : ℂ) else 0)
    V hprepare (fun _ => a)
  simpa only [Pi.smul_def, smul_eq_mul, mul_ite, mul_one, mul_zero] using h

end PESS.UniformSetup
