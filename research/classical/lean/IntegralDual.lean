import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith

/-! A bounded integral dual for a set of independent rows with small entries. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open Module Submodule Matrix Finset
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι]

theorem subfamily {V : Type} [AddCommGroup V] [Module ℚ V] (f : ι → V)
    {n : ℕ} (h : finrank ℚ (span ℚ (Set.range f)) = n) :
    ∃ a : Fin n → ι, Function.Injective a ∧
      span ℚ (Set.range (f ∘ a)) = span ℚ (Set.range f) ∧ LinearIndependent ℚ (f ∘ a) := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℚ f
  let : Fintype κ := Fintype.ofInjective a ha
  have hn : Fintype.card κ = n := by rwa [← finrank_span_eq_card hl,hs]
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_, hl.comp e e.injective⟩
  rw [← Function.comp_assoc, e.surjective.range_comp, hs]

variable [DecidableEq ι] {m : ℕ}

theorem minor_exists (B : ι → Fin m → ℤ)
    (hl : LinearIndependent ℚ (fun i j => (B i j : ℚ))) :
    ∃ a : ι → Fin m, (Matrix.of fun i j => B i (a j)).det ≠ 0 := by
  let M : Matrix ι (Fin m) ℚ := Matrix.of fun i j => (B i j : ℚ)
  have hc : finrank ℚ (span ℚ (Set.range M.col)) = Fintype.card ι := by
    rw [← M.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hl
  obtain ⟨a, _, _, h⟩ := subfamily M.col hc
  let a' := a ∘ (Fintype.equivFin ι)
  let N := Matrix.of fun i j => B i (a' j)
  let C := (Int.castRingHom ℚ).mapMatrix N
  have hC : LinearIndependent ℚ C.col := h.comp _ (Fintype.equivFin ι).injective
  have hd := ((C.isUnit_iff_isUnit_det).mp (linearIndependent_col_iff_isUnit.mp hC)).ne_zero
  refine ⟨a', fun h0 => hd ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix N).det = 0
  rw [← RingHom.map_det,show N.det = 0 from h0, map_zero]

omit [Fintype ι] in
private theorem prod_abs (f : ι → ℤ) (h : ∀ i, (f i).natAbs ≤ 16) (t : Finset ι) :
    (∏ i ∈ t, f i).natAbs ≤ 16^t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,Int.natAbs_mul,card_insert_of_notMem hi,pow_succ']
    exact Nat.mul_le_mul (h i) ih

theorem det_le (M : Matrix ι ι ℤ) (hs : Fintype.card ι ≤ 18)
    (hb : ∀ i j, (M i j).natAbs ≤ 16) :
    M.det.natAbs ≤ Nat.factorial 18 * 16^18 := by
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Equiv.Perm ι, (16:ℕ)^18)
  · apply sum_le_sum
    intro σ _
    rw [Int.natAbs_mul,Int.cast_id,Int.natAbs_of_isUnit (Equiv.Perm.sign σ).isUnit, one_mul]
    apply (prod_abs _ (fun i => hb (σ i) i) _).trans
    rw [card_univ]
    exact Nat.pow_le_pow_right (by decide) hs
  · rw [sum_const, card_univ, Fintype.card_perm, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le hs)

theorem adj_le (M : Matrix ι ι ℤ) (hs : Fintype.card ι ≤ 18)
    (hb : ∀ i j, (M i j).natAbs ≤ 16) (i j : ι) :
    (M.adjugate i j).natAbs ≤ Nat.factorial 18 * 16^18 := by
  rw [Matrix.adjugate_apply]
  apply det_le _ hs
  intro u v
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs <;> first | exact hb _ _ | decide

theorem integral_dual (B : ι → Fin m → ℤ)
    (hl : LinearIndependent ℚ (fun i j => (B i j : ℚ)))
    (hs : Fintype.card ι ≤ 18) (hb : ∀ i j, (B i j).natAbs ≤ 16) :
    ∃ (d : ℤ) (S : (ι → ℤ) → Fin m → ℤ),
      d ≠ 0 ∧ d.natAbs ≤ Nat.factorial 18 * 16^18 ∧
      (∀ y i, ∑ j, B i j * S y j = d * y i) ∧
      (∀ (p : ℕ) y, (∀ i, (y i).natAbs ≤ p) →
        ∀ j, (S y j).natAbs ≤ 18 * 18 * (Nat.factorial 18 * 16^18) * p) := by
  obtain ⟨a, ha⟩ := minor_exists B hl
  let M := Matrix.of fun i j => B i (a j)
  have hm : ∀ i j, (M i j).natAbs ≤ 16 := fun i j => hb i (a j)
  let S (y : ι → ℤ) (j : Fin m) := ∑ i, if a i = j then M.cramer y i else 0
  refine ⟨M.det,S,ha,det_le M hs hm,?_,?_⟩
  · intro y i
    have hc := congrFun (M.mulVec_cramer y) i
    change ∑ k, B i (a k) * M.cramer y k = M.det * y i at hc
    simp only [S,mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simpa using hc
  · intro p y hy j
    let D := Nat.factorial 18 * 16^18
    have hcm (i : ι) : (M.cramer y i).natAbs ≤ 18 * (D*p) := by
      rw [Matrix.cramer_eq_adjugate_mulVec]
      change (∑ k, M.adjugate i k * y k).natAbs ≤ _
      apply (Int.natAbs_sum_le _ _).trans
      apply le_trans (b := ∑ _ : ι, D*p)
      · apply sum_le_sum
        intro k _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (adj_le M hs hm i k) (hy k)
      · rw [sum_const, card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hs
    apply (Int.natAbs_sum_le _ _).trans
    apply le_trans (b := ∑ _ : ι, 18*(D*p))
    · apply sum_le_sum
      intro i _
      split
      · exact hcm i
      · exact Nat.zero_le _
    · rw [sum_const, card_univ, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hs).trans_eq (by simp only [D,mul_assoc])

end
end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.subfamily
#print axioms PESS.ClassicalBridge.Matrices.Pivot.minor_exists
#print axioms PESS.ClassicalBridge.Matrices.Pivot.det_le
#print axioms PESS.ClassicalBridge.Matrices.Pivot.adj_le
#print axioms PESS.ClassicalBridge.Matrices.Pivot.integral_dual
