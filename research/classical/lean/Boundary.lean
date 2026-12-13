import Grid
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-! The boundary loss for a family of bounded translations. A coordinate
which can cross a face is independent of the exact equations, and fixing
it removes one more degree of freedom. -/
namespace PESS.Grid
open Module Submodule Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

theorem growth (U H n : ℕ) :
    (U+H)^(n+1) ≤ U^(n+1) + (n+1)*H*(U+H)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (U+H) ih
    have e := Nat.mul_le_mul_right H (Nat.pow_le_pow_left (Nat.le_add_right U H) (n+1))
    rw [pow_succ (U+H) (n+1)]
    refine h.trans ?_
    rw [pow_succ U (n+1),pow_succ (U+H) n] at *
    nlinarith only [e]

theorem expand {U H n : ℕ} (h : 2*n*H ≤ U) : (U+H)^n ≤ 2*U^n := by
  cases n with
  | zero => simp
  | succ n =>
    have hh := Nat.mul_le_mul_right ((U+H)^n) (h.trans (Nat.le_add_right U H))
    have hg := growth U H n
    rw [pow_succ (U+H) n] at hg ⊢
    nlinarith only [hh,hg]

def band (c : ℤ) (U H : ℕ) : Finset ℤ :=
  Ico (c-H) c ∪ Ico (c+U) (c+U+H)

theorem band_card (c : ℤ) (U H : ℕ) : (band c U H).card ≤ 2*H := by
  apply (card_union_le _ _).trans
  rw [Int.card_Ico,Int.card_Ico]
  omega

def outside (c : Vec m) (U : ℕ) (j : Fin m) (x : Vec m) :=
  x j < c j ∨ c j + U ≤ x j

def lower (c : Vec m) (H : ℕ) : Vec m := fun i => c i - H

theorem side (S : Finset (Vec m)) (E : Rows m) (c : Vec m) (U H : ℕ)
    (hu : 0 < U) (hb : ∀ x ∈ S, box (lower c H) (U+2*H) x)
    (he : ∀ x ∈ S, null E x)
    (hm : ∀ x ∈ S, ∀ j, outside c U j x → basis j ∉ E) (j : Fin m) :
    (S.filter (outside c U j)).card ≤ 2*H*(U+2*H)^(m-(finrank ℚ E+1)) := by
  by_cases hj : basis j ∈ E
  · have hs : S.filter (outside c U j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hm x (mem_filter.mp hx).1 j (mem_filter.mp hx).2 hj
    rw [hs,card_empty]
    exact Nat.zero_le _
  let f (z : ℤ) := S.filter fun x => x j = z
  have hs : S.filter (outside c U j) ⊆ (band (c j) U H).biUnion f := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨x j, ?_, mem_filter.mpr ⟨hx,rfl⟩⟩
    have hg := hb x hx j
    simp only [lower] at hg
    simp only [band,mem_union,mem_Ico]
    unfold outside at ho
    omega
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun z _ => slice S E _ _ (by omega) hb he j z hj)).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (band_card _ _ _)

theorem compare (S T : Finset (Vec m)) (E : Rows m) (c : Vec m) (U H : ℕ)
    (hu : 0 < U) (hb : ∀ x ∈ S, box (lower c H) (U+2*H) x)
    (he : ∀ x ∈ S, null E x)
    (hm : ∀ x ∈ S, ∀ j, outside c U j x → basis j ∉ E)
    (hi : ∀ x ∈ S, box c U x → x ∈ T)
    (hf : 4*m*H ≤ U) :
    S.card ≤ T.card + 4*m*H*U^(m-(finrank ℚ E+1)) := by
  let f (j : Fin m) := S.filter (outside c U j)
  have hs : S ⊆ T ∪ (univ.biUnion f) := by
    intro x hx
    by_cases h : box c U x
    · exact mem_union_left _ (hi x hx h)
    unfold box at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
      ⟨hx,show x j < c j ∨ c j + (U:ℤ) ≤ x j by omega⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun j _ => side S E c U H hu hb he hm j)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have h : 2*(m-(finrank ℚ E+1))*(2*H) ≤ U := by
    apply le_trans _ hf
    calc
      _ ≤ 2*m*(2*H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
  exact (Nat.mul_le_mul_left m (Nat.mul_le_mul_left (2*H) (expand h))).trans
    (le_of_eq (by ring))

set_option pp.fullNames true
#print axioms expand
#print axioms side
#print axioms compare
end
end PESS.Grid
