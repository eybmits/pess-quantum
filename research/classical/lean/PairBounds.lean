import PairGrid
import RankProduct
import GraphSum

/-! Regular pairs cost one boundary layer. Exceptional pairs are charged
against the probability and cardinality of one lifted fibre. -/
namespace PESS.ClassicalBridge.Matrices.Pairs
open ClassicalMass ClassicalMass.Transfer SparseProjection Module
open Pivot Parameters Typical Finset Classical
open Fibre (A)
noncomputable section
set_option maxHeartbeats 650000
set_option exponentiation.threshold 100001
variable {m : ℕ}

private theorem normalize {L X Y k U m D : ℕ} (h : L*X ≤ Y + D*U^(m-k))
    (hu : 0 < U) (hk : k ≤ m) :
    ((L:ℝ)*X-Y) / (U:ℝ)^m ≤ (D:ℝ) / (U:ℝ)^k := by
  have ht : (L:ℝ)*X-Y ≤ D*(U:ℝ)^(m-k) := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h
  have hp : (0:ℝ) < U := by exact_mod_cast hu
  apply (div_le_div_of_nonneg_right ht (pow_pos hp _).le).trans
  apply le_of_eq
  rw [div_eq_div_iff (pow_pos hp _).ne' (pow_pos hp _).ne',mul_assoc, ← pow_add,
    Nat.sub_add_cancel hk]

def loss (P : Params) (v w : Columns m) : ℕ :=
  let r := Fibre.rank v (A w)
  P.a^(r 0-r 4)*P.b^(r 1-r 4)*P.c^(r 2-r 4)*P.d^(r 3-r 4)

theorem regular (P : Params) (q : Point (m+6)) (v w : Columns m)
    (hv : v ∈ candidates m) (hw : w ∈ candidates m) (C : Combined P v w)
    (hf : 4*m*margin P ≤ P.U) (hm : 3 ≤ m) (hr : Fibre.rank v (A w) 0 = 0) :
    contribution P q v w ≤
      4 * (↑(4*shiftFactor:ℕ):ℝ) * (m:ℝ) * P.a * P.b * P.c * P.d / (P.U:ℝ)^3 *
      (20 * (population m:ℝ))^2 := by
  have h := (translated P q v w hv hw C hf).2
  obtain ⟨hs,hb,h₁,h₂,h₃⟩ := regular_ranks v w (mem.mp hw).2.2 hr
  have hl := rank_product P v w (mem.mp hw).2.2 C
  simp only [hr,h₁,h₂,h₃,hb,Nat.sub_zero,pow_zero,mul_one] at hl
  rw [hs, ← hl] at h
  unfold contribution
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (normalize h (NeZero.pos _) hm).trans
  apply le_of_eq
  unfold margin
  push_cast
  ring

theorem upper (P : Params) (q : Point (m+6)) (v w : Columns m)
    (hv : v ∈ candidates m) (hw : w ∈ candidates m) (C : Combined P v w)
    (hf : 4*m*margin P ≤ P.U) (hm : 3 ≤ m) :
    contribution P q v w ≤
      2 * (loss P v w:ℝ) / (P.U:ℝ)^(2-Fibre.rank v (A w) 4) *
      (20 * (population m:ℝ))^2 := by
  have h := (translated P q v w hv hw C hf).1
  have hs := (rank_sum v w (mem.mp hw).2.2).1
  have h' : (Fintype.card (Label P))*(same P q v w).card ≤
      (both P q v w).card + 2 * loss P v w * P.U^(m-(2-Fibre.rank v (A w) 4)) := by
    rw [rank_product P v w (mem.mp hw).2.2 C]
    rw [show 2-Fibre.rank v (A w) 4 = finrank ℚ (exactSpace (A v) (A w) 1) by omega]
    apply Nat.le_add_left_of_le
    rw [Nat.mul_right_comm C.N, Nat.mul_right_comm 2]
    exact Nat.mul_le_mul_right _ h
  unfold contribution
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using normalize h' (NeZero.pos _) (by omega)

theorem group_bound (v w : Columns m) :
    (group (candidates m) w v).card ^ 100000 ≤ Fibre.envelope m (Fibre.cost v (A w)) := by
  apply Fibre.fibre_card _ _ _
  · intro z hz
    exact (mem.mp (mem_filter.mp hz).1).1
  · intro z hz
    exact (mem_filter.mp hz).2.symm

set_option pp.fullNames true
#print axioms regular
#print axioms upper
#print axioms group_bound
end
end PESS.ClassicalBridge.Matrices.Pairs
