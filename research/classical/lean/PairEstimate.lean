import PairBounds
import TranslationFit

/-! No asymptotic or probabilistic input is needed for the second
moment. The negative term is used only on the regular part. -/
namespace PESS.ClassicalBridge.Matrices.Pairs
open ClassicalMass ClassicalMass.Transfer SparseProjection Module
open Pivot Parameters Typical Finset Classical Filter Topology
open Fibre (A)
noncomputable section
set_option maxHeartbeats 650000
set_option exponentiation.threshold 100001
variable {m : ℕ}

theorem exceptional (P : Params) (q : Point (m+6)) (v w : Columns m)
    (hv : v ∈ candidates m) (hw : w ∈ candidates m) (C : Combined P v w)
    (hf : 4*m*margin P ≤ P.U) (hm : 3 ≤ m) (hs : Sizes P p₀ p₁ p₂ p₃ m)
    (hr : Fibre.rank v (A w) 0 ≠ 0) :
    (group (candidates m) w v).card * (prob v * contribution P q v w) ≤
      exceptionalError p₀ p₁ p₂ p₃ m := by
  let r := Fibre.rank v (A w)
  have hw' := (mem.mp hw).2.2
  have hb (i : ℕ) (hi : i ≤ 4) : r i ≤ 16 := by
    refine (r_bounds _ _ _ _).trans ?_
    rw [Fibre.level_dim i hi]
    exact Nat.div_le_self _ _
  let b : Fin 2 := ⟨r 4,Nat.lt_succ_of_le (rank_sum v w hw').2⟩
  have h := exceptional_rate hs b (r 0) (r 1) (r 2) (r 3) _ _
    (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
    (group_bound v w) (rank_gap v w hw' hr)
  have hu := upper P q v w hv hw C hf hm
  have hp := typical_probability (by omega) v (mem.mp hv).1
  have h₁ := mul_le_mul_of_nonneg_left hu (prob_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right hp (show 0 ≤
      2 * (loss P v w:ℝ) / (P.U:ℝ)^(2-Fibre.rank v (A w) 4) *
      (20 * (population m:ℝ))^2 by positivity)
  apply (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  simp only [loss,Nat.cast_mul,Nat.cast_pow]
  exact h

def error (G : Finset Graph) (m : ℕ) : ℝ :=
  regularError p₀ p₁ p₂ p₃ (↑(4*shiftFactor:ℕ)) m +
  G.card * exceptionalError p₀ p₁ p₂ p₃ m

theorem error_limit (G : Finset Graph) : Tendsto (error G) atTop (𝓝 0) := by
  have h := (regular_limit p₀ p₁ p₂ p₃ (↑(4*shiftFactor:ℕ))).add
    ((exceptional_limit p₀ p₁ p₂ p₃).const_mul (G.card : ℝ))
  rw [mul_zero,add_zero] at h
  exact h

theorem second (P : Params) (q : Point (m+6)) (hm : 3 ≤ m)
    (hs : Sizes P p₀ p₁ p₂ p₃ m) (hf : 4*m*margin P ≤ P.U)
    (G : Finset Graph) (hg : ∀ w v : Columns m, graph w v ∈ G) :
    (trial (actual P m) q).second ≤ error G m := by
  have hd := regular_nonneg p₀ p₁ p₂ p₃ (↑(4*shiftFactor:ℕ)) (Nat.cast_nonneg _) m
  have he := exceptional_nonneg p₀ p₁ p₂ p₃ m
  rw [expansion P (by omega)]
  apply weighted _ _ _ (add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) he))
  intro w hw
  apply by_graph _ w G (fun v _ => hg w v) _ _ _ hd he
  intro v hv
  obtain ⟨C⟩ := translations P v w hs
  by_cases hr : Fibre.rank v (A w) 0 = 0
  · exact Or.inl ((regular P q v w hv hw C hf hm hr).trans
      (regular_rate hs _ (Nat.cast_nonneg _)))
  · exact Or.inr (exceptional P q v w hv hw C hf hm hs hr)

theorem estimate : Search.PairEstimate := by
  obtain ⟨G,hg⟩ := finite_graphs
  refine ⟨error G,error_limit G,?_⟩
  filter_upwards [sizes,eventually_fit (4*shiftFactor),eventually_ge_atTop 3] with m hs hf hm q _
  apply second (settings m) q hm hs _ G hg
  unfold margin
  rw [← mul_assoc,Nat.mul_right_comm 4 m]
  exact hf

set_option pp.fullNames true
#print axioms exceptional
#print axioms error_limit
#print axioms second
#print axioms estimate
end
end PESS.ClassicalBridge.Matrices.Pairs
