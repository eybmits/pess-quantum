import Projection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Integer points in a box subject to exact rational equations.
One additional coordinate can be fixed whenever it is nonconstant
on the solution space. -/
namespace PESS.Grid
open Module Submodule SparseProjection Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

abbrev Vec (m : ℕ) := Fin m → ℤ
abbrev Rows (m : ℕ) := Submodule ℚ (Fin m → ℚ)

def form (x : Vec m) : (Fin m → ℚ) →ₗ[ℚ] ℚ where
  toFun a := ∑ i, a i * (x i : ℚ)
  map_add' a b := by simp [add_mul,sum_add_distrib]
  map_smul' c a := by simp [mul_sum,mul_assoc]

def basis (j : Fin m) : Fin m → ℚ := Pi.basisFun ℚ (Fin m) j

@[simp] theorem eval (x : Vec m) (j : Fin m) : form x (basis j) = x j := by
  simp [form,basis,Pi.single_apply]

theorem add (x y : Vec m) (a : Fin m → ℚ) :
    form (x+y) a = form x a + form y a := by simp [form,mul_add,sum_add_distrib]

def box (c : Vec m) (U : ℕ) (x : Vec m) :=
  ∀ i, c i ≤ x i ∧ x i < c i + U

theorem count (S : Finset (Vec m)) (E : Rows m) (c : Vec m) (U : ℕ)
    (hu : 0 < U) (hb : ∀ x ∈ S, box c U x)
    (he : ∀ x ∈ S, ∀ y ∈ S, E ≤ (form x).eqLocus (form y)) :
    S.card ≤ U^(m-finrank ℚ E) := by
  obtain ⟨I,hn,hi⟩ := choose_free (K := ℚ) basis ⊤ E
    (Pi.basisFun ℚ (Fin m)).span_eq le_top
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hn
  let code (x : ↥S) (i : ↥I) : Fin U :=
    ⟨(x.val i.val - c i.val).toNat, by
      obtain ⟨h,g⟩ := hb x.val x.property i.val
      omega⟩
  have inj : Function.Injective code := by
    intro x y h
    have hh : ⊤ ≤ (form x.val).eqLocus (form y.val) := by
      apply hi _ (he _ x.property _ y.property)
      intro i hmem
      change form _ _ = form _ _
      rw [eval,eval]
      have ht := congrArg Fin.val (congrFun h ⟨i,hmem⟩)
      change (x.val i - c i).toNat = (y.val i - c i).toNat at ht
      have ha := (hb _ x.property i).1
      have hb' := (hb _ y.property i).1
      exact_mod_cast (show x.val i = y.val i by omega)
    apply Subtype.ext
    funext j
    have hj : form x.val (basis j) = form y.val (basis j) := hh mem_top
    rw [eval,eval] at hj
    exact_mod_cast hj
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right hu (by omega))

def null (E : Rows m) (x : Vec m) := E ≤ (form x).ker

theorem null_add {E : Rows m} {x y : Vec m} (hx : null E x) (hy : null E y) :
    null E (x+y) := by
  intro a ha
  change form _ _ = 0
  rw [add, show form x a = 0 from hx ha, show form y a = 0 from hy ha, add_zero]

theorem count_null (S : Finset (Vec m)) (E : Rows m) (c : Vec m) (U : ℕ)
    (hu : 0 < U) (hb : ∀ x ∈ S, box c U x) (he : ∀ x ∈ S, null E x) :
    S.card ≤ U^(m-finrank ℚ E) := by
  apply count S E c U hu hb
  intro x hx y hy a ha
  exact (show form x a = 0 from he x hx ha).trans (show form y a = 0 from he y hy ha).symm

theorem slice (S : Finset (Vec m)) (E : Rows m) (c : Vec m) (U : ℕ)
    (hu : 0 < U) (hb : ∀ x ∈ S, box c U x) (he : ∀ x ∈ S, null E x)
    (j : Fin m) (a : ℤ) (hj : basis j ∉ E) :
    (S.filter (fun x => x j = a)).card ≤ U^(m-(finrank ℚ E+1)) := by
  let W := E ⊔ (ℚ ∙ basis j)
  have hl : E < W := lt_of_le_not_ge le_sup_left (fun h => hj
    ((span_singleton_le_iff_mem _ _).mp (le_trans le_sup_right h)))
  have hh := Submodule.finrank_lt_finrank_of_lt hl
  refine le_trans (count _ W c U hu (fun x hx => hb x (mem_filter.mp hx).1) ?_)
    (Nat.pow_le_pow_right hu (by omega))
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
  refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr ?_)
  · intro b h
    exact (show form x b = 0 from he x h₁ h).trans (show form y b = 0 from he y h₃ h).symm
  · change form x (basis j) = form y (basis j)
    rw [eval,eval,h₂,h₄]

set_option pp.fullNames true
#print axioms count
#print axioms count_null
#print axioms slice
end
end PESS.Grid
