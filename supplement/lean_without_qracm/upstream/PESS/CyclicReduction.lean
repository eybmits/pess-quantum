module

public import PESS.CarryCore
public import PESS.CyclicPadding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
# Excess accounting for the cyclic padding reduction

The map into the padded domain is constructed explicitly. Every central
level contains one copy of each original residue fiber; an injective
output encoding makes the aggregate excess bound follow from monotonicity.
This closes the counting reduction, not the cost of its quantum solver.
-/

open scoped BigOperators

namespace PESS.CyclicReduction

open PESS.CarryCore PESS.CyclicPadding

section ExcessProduct

variable {α β γ : Type*} [Fintype α] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [DecidableEq α] in
/-- Independent copies with distinguishable output labels multiply excess exactly. -/
theorem totalExcess_product (f : α → β) :
    totalExcess (fun x : α × γ => (f x.1, x.2)) =
      Fintype.card γ * totalExcess f := by
  have himage :
      Finset.univ.image (fun x : α × γ => (f x.1, x.2)) =
        (Finset.univ.image f) ×ˢ (Finset.univ : Finset γ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_product, and_true]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.1, congrArg Prod.fst ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(a, x.2), Prod.ext ha rfl⟩
  unfold totalExcess excess
  rw [himage, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_prod]
  rw [← Nat.sub_mul, Nat.mul_comm]

end ExcessProduct

section Central

variable {α : Type*}

def residueKey (g : α → ℕ) (q : ℕ) (hq : 0 < q) (x : α) : Fin q :=
  ⟨g x % q, Nat.mod_lt _ hq⟩

/-- Number of central levels, written to retain natural-number boundary cases. -/
def centralCount (ell H : ℕ) : ℕ := H - (ell - 1)

def centralLevel (ell H : ℕ) (h : Fin (centralCount ell H)) : ℕ :=
  ell - 1 + h.val

theorem centralLevel_bounds {ell H : ℕ} (hell : ell ≤ H)
    (h : Fin (centralCount ell H)) :
    ell - 1 ≤ centralLevel ell H h ∧ centralLevel ell H h < H := by
  have hh := h.isLt
  simp only [centralCount, centralLevel] at *
  omega

/-- The required auxiliary height is found by one integer quotient and subtraction. -/
def centralLift (g : α → ℕ) (q ell H : ℕ) (hell : ell ≤ H)
    (x : α × Fin (centralCount ell H)) : α × Fin H :=
  (x.1, ⟨centralLevel ell H x.2 - g x.1 / q,
    lt_of_le_of_lt (Nat.sub_le _ _) (centralLevel_bounds hell x.2).2⟩)

theorem quotient_le_level (g : α → ℕ) {q ell H : ℕ}
    (hq : 0 < q) (hg : ∀ x, g x < ell * q)
    (x : α × Fin (centralCount ell H)) :
    g x.1 / q ≤ centralLevel ell H x.2 := by
  have hk := (Nat.div_lt_iff_lt_mul hq).2 (hg x.1)
  simp only [centralLevel]
  omega

theorem centralLift_injective (g : α → ℕ) {q ell H : ℕ}
    (hq : 0 < q) (hg : ∀ x, g x < ell * q) (hell : ell ≤ H) :
    Function.Injective (centralLift g q ell H hell) := by
  intro x y hxy
  have hx : x.1 = y.1 := by
    simpa only [centralLift] using congrArg Prod.fst hxy
  apply Prod.ext hx
  apply Fin.ext
  have hh := congrArg (fun z : α × Fin H => z.2.val) hxy
  have hqx := quotient_le_level g hq hg x
  have hqy := quotient_le_level g hq hg y
  simp only [centralLift, centralLevel] at hh hqx hqy
  rw [hx] at hh hqx
  omega

def centralOutput (q ell H : ℕ)
    (x : Fin q × Fin (centralCount ell H)) : ℕ :=
  x.1.val + centralLevel ell H x.2 * q

theorem centralOutput_injective {q ell H : ℕ} (hq : 0 < q) :
    Function.Injective (centralOutput q ell H) := by
  intro x y hxy
  have hmod := congrArg (fun n => n % q) hxy
  have hm : x.1.val = y.1.val := by
    simpa [centralOutput, Nat.add_mod, Nat.mod_eq_of_lt x.1.isLt,
      Nat.mod_eq_of_lt y.1.isLt] using hmod
  apply Prod.ext (Fin.ext hm)
  apply Fin.ext
  unfold centralOutput centralLevel at hxy
  have hmul : (ell - 1 + x.2.val) * q = (ell - 1 + y.2.val) * q := by omega
  have h := Nat.mul_right_cancel hq hmul
  omega

theorem centralLift_key (g : α → ℕ) {q ell H : ℕ}
    (hq : 0 < q) (hg : ∀ x, g x < ell * q) (hell : ell ≤ H)
    (x : α × Fin (centralCount ell H)) :
    augmentedKey g q H (centralLift g q ell H hell x) =
      centralOutput q ell H (residueKey g q hq x.1, x.2) := by
  have hk := quotient_le_level g hq hg x
  have hdecomp := Nat.mod_add_div (g x.1) q
  have hsum := Nat.sub_add_cancel hk
  simp only [augmentedKey, centralLift, centralOutput, residueKey]
  nlinarith

/-- Each central level contributes the complete original modular excess. -/
theorem padded_excess_lower_bound [Fintype α] [DecidableEq α]
    (g : α → ℕ) {q ell H : ℕ}
    (hq : 0 < q) (hg : ∀ x, g x < ell * q) (hell : ell ≤ H) :
    centralCount ell H * totalExcess (residueKey g q hq) ≤
      totalExcess (augmentedKey g q H) := by
  have h := totalExcess_embedding
    (centralLift_injective g hq hg hell)
    (centralOutput_injective (ell := ell) (H := H) hq)
    (centralLift_key g hq hg hell)
  simpa only [totalExcess_product, Fintype.card_fin] using h

/-- In the paper's nonempty-bit regime the level count is `H - ell + 1`. -/
theorem centralCount_eq {ell H : ℕ} (hell0 : 1 ≤ ell) (hellH : ell ≤ H) :
    centralCount ell H = H - ell + 1 := by
  unfold centralCount
  omega

theorem centralCount_at_least_half {ell H : ℕ} (hH : 2 * ell ≤ H) :
    H ≤ 2 * centralCount ell H := by
  unfold centralCount
  omega

/-- The transformed numerical promise of the dense-excess solver is valid. -/
theorem transformed_threshold {M S Delta ell H : ℝ}
    (hM : 0 ≤ M) (hS : 0 < S) (hDelta : M / S ≤ Delta)
    (hell : 0 ≤ ell) (hH : 2 * ell ≤ H) :
    H * M / (2 * S) ≤ (H - ell + 1) * Delta := by
  have hDelta0 : 0 ≤ Delta := le_trans (div_nonneg hM hS.le) hDelta
  have hHS : 0 < 2 * S := by positivity
  have hd : M ≤ S * Delta := by simpa [mul_comm] using (div_le_iff₀ hS).mp hDelta
  apply (div_le_iff₀ hHS).mpr
  have hc : 0 ≤ H - ell + 1 := by linarith
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd), mul_nonneg hM (show 0 ≤ H - 2 * ell + 2 by linarith)]

end Central

end PESS.CyclicReduction
