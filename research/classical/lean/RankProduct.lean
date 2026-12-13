import Combined
import Fibre

/-! The exact rank, lifted fibre and number of possible translations use
the same rank profile. In particular a regular pair has as many translations
as there are balanced labels. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open Module Submodule SparseProjection Fibre ClassicalSurvival.SixSeed
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

theorem one_level (k : ℕ) (hk : k ≤ 4) : (1 : Rows) ∈ level k := by
  rw [level,dite_eq_left hk]
  exact ones_mem ℚ (Fibre.size k hk)

theorem root_level : level 4 = ℚ ∙ (1 : Rows) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (span_singleton_le_iff_mem _ _).mpr (one_level 4 le_rfl)
  · rw [level_dim _ le_rfl, finrank_span_singleton (one_ne_zero : (1 : Rows) ≠ 0)]
    exact le_rfl

theorem rank_sum (v w : Columns m) (hw : A w 1 ≠ 0) :
    Fibre.rank v (A w) 4 + finrank ℚ (exactSpace (A v) (A w) 1) = 2 ∧
    Fibre.rank v (A w) 4 ≤ 1 := by
  constructor
  · rw [Fibre.rank, root_level]
    exact root_identity _ _ _ hw
  · apply (r_bounds _ _ _ _).trans
    rw [level_dim 4 le_rfl]
    exact le_rfl

theorem regular_ranks (v w : Columns m) (hw : A w 1 ≠ 0)
    (hr : Fibre.rank v (A w) 0 = 0) :
    finrank ℚ (exactSpace (A v) (A w) 1) = 2 ∧ Fibre.rank v (A w) 4 = 0 ∧
      Fibre.rank v (A w) 1 = 0 ∧ Fibre.rank v (A w) 2 = 0 ∧ Fibre.rank v (A w) 3 = 0 := by
  have hall (k : ℕ) : Fibre.rank v (A w) k = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← hr]
    exact (increment (A v) (A w) 1 (show level k ≤ level 0 by rw [level_zero]; exact le_top)).1
  have hs := (rank_sum v w hw).1
  rw [hall 4,zero_add] at hs
  exact ⟨hs,hall 4,hall 1,hall 2,hall 3⟩

theorem ell_plus (v w : Columns m) (hw : A w 1 ≠ 0) (k : ℕ) (hk : k ≤ 4) :
    ell v w k + (Fibre.rank v (A w) k - Fibre.rank v (A w) 4) = nodes k - 1 := by
  have h := level_identity (A v) (A w) 1 (level k) hw (one_level k hk)
  rw [level_dim k hk,← root_level] at h
  have hsub : level 4 ≤ level k := by
    rw [root_level]
    exact (span_singleton_le_iff_mem _ _).mpr (one_level k hk)
  have he := (increment (A v) (A w) 1 hsub).1
  unfold ell Fibre.rank
  omega

theorem rank_product (P : Params) (v w : Columns m) (hw : A w 1 ≠ 0)
    (C : Combined P v w) :
    Fintype.card (Label P) = C.N *
      (P.a^(Fibre.rank v (A w) 0 - Fibre.rank v (A w) 4) *
       P.b^(Fibre.rank v (A w) 1 - Fibre.rank v (A w) 4) *
       P.c^(Fibre.rank v (A w) 2 - Fibre.rank v (A w) 4) *
       P.d^(Fibre.rank v (A w) 3 - Fibre.rank v (A w) 4)) := by
  have h0 := ell_plus v w hw 0 (by decide)
  have h1 := ell_plus v w hw 1 (by decide)
  have h2 := ell_plus v w hw 2 (by decide)
  have h3 := ell_plus v w hw 3 (by decide)
  unfold Label
  rw [card_labels, C.size]
  rw [show nodes 0 - 1 = 15 from rfl] at h0
  rw [show nodes 1 - 1 = 7 from rfl] at h1
  rw [show nodes 2 - 1 = 3 from rfl] at h2
  rw [show nodes 3 - 1 = 1 from rfl] at h3
  have hp (x : ℕ) {a b c : ℕ} (h : a+b=c) : x^c = x^a * x^b := by rw [← h,pow_add]
  conv_lhs =>
    rw [← pow_one P.d,hp P.a h0,hp P.b h1,hp P.c h2,hp P.d h3]
  ac_rfl

theorem rank_gap (v w : Columns m) (hw : A w 1 ≠ 0) (hr : Fibre.rank v (A w) 0 ≠ 0) :
    SixteenBudget.num (Fibre.rank v (A w) 4) (Fibre.rank v (A w) 0) (Fibre.rank v (A w) 1)
      (Fibre.rank v (A w) 2) (Fibre.rank v (A w) 3) + Fibre.cost v (A w) + 31 ≤ 598050 := by
  have h := exceptional_budget (A v) (A w) hw hr
  have hs := (rank_sum v w hw).1
  have hb : 2 - finrank ℚ (exactSpace (A v) (A w) 1) = Fibre.rank v (A w) 4 := by omega
  dsimp only at h
  rw [hb] at h
  refine le_trans (Nat.add_le_add_left ?_ _) h
  split <;> decide

end
end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.rank_sum
#print axioms PESS.ClassicalBridge.Matrices.Pivot.regular_ranks
#print axioms PESS.ClassicalBridge.Matrices.Pivot.ell_plus
#print axioms PESS.ClassicalBridge.Matrices.Pivot.rank_product
#print axioms PESS.ClassicalBridge.Matrices.Pivot.rank_gap
