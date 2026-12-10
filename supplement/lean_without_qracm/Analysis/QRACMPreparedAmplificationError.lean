import Analysis.QRACMPreparedAmplification
import PESS.QuantumStateMetric

/-! Stability of the actual reflections when the prepared state changes. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumStateMetric
open scoped InnerProductSpace BigOperators

noncomputable section

variable {X : Type} [Fintype X]

private theorem overlap_norm_bound (u v : State X) :
    ‖overlap u v‖ ≤ ‖vector u‖ * ‖vector v‖ := by
  have h : overlap u v = ⟪vector u,vector v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold overlap dotProduct
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  rw [h]
  exact norm_inner_le_norm _ _

private theorem norm_normalized (u : State X) (hu : mass u = 1) : ‖vector u‖ = 1 := by
  have h := vector_norm_sq u
  rw [hu] at h
  nlinarith [norm_nonneg (vector u)]

private theorem sourceReflect_drift (s t u : State X) (hs : mass s = 1) (ht : mass t = 1) :
    ‖vector (sourceReflect s u - sourceReflect t u)‖ ≤
      4 * ‖vector (s-t)‖ * ‖vector u‖ := by
  have h : vector (sourceReflect s u - sourceReflect t u) =
      (2*overlap s u) • vector (s-t) + (2*overlap (s-t) u) • vector t := by
    ext x
    simp only [vector,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Pi.sub_apply,
      sourceReflect,overlap_sub_left]
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,norm_mul,Complex.norm_ofNat,norm_normalized t ht]
  have h₁ := overlap_norm_bound s u
  rw [norm_normalized s hs,one_mul] at h₁
  have h₂ := overlap_norm_bound (s-t) u
  have h₃ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (vector (s-t)))
  nlinarith only [h₂,h₃]

omit [Fintype X] in
private theorem phaseFlip_sub (mark : X → Bool) (u v : State X) :
    phaseFlip mark (u-v) = phaseFlip mark u - phaseFlip mark v := by
  funext x
  cases h : mark x <;> simp [phaseFlip,h,sub_eq_add_neg,add_comm]

private theorem sourceReflect_sub (s u v : State X) :
    sourceReflect s (u-v) = sourceReflect s u - sourceReflect s v := by
  funext x
  simp only [sourceReflect,overlap_sub_right,Pi.sub_apply]
  ring

private theorem step_distance (s : State X) (hs : mass s = 1) (mark : X → Bool) (u v : State X) :
    ‖vector (step s mark u - step s mark v)‖ = ‖vector (u-v)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [vector_norm_sq,step,← sourceReflect_sub,← phaseFlip_sub,sourceReflect_mass _ _ hs,phaseFlip_mass]

/-- The state error after `j` actual reflections grows by at most
`(4*j+1)` times the source preparation's Euclidean error. -/
theorem prepared_run_drift (s t : State X) (hs : mass s = 1) (ht : mass t = 1) (mark : X → Bool) (j : ℕ) :
    ‖vector (run s mark j - run t mark j)‖ ≤ (4*(j:ℝ)+1)*‖vector (s-t)‖ := by
  induction j with
  | zero => simp [run]
  | succ k ih =>
    have ht' : mass (phaseFlip mark (run t mark k)) = 1 := by
      rw [phaseFlip_mass,run_mass_normalized _ _ ht]
    have hd := sourceReflect_drift s t (phaseFlip mark (run t mark k)) hs ht
    rw [norm_normalized _ ht',mul_one] at hd
    have hl := norm_sub_le_norm_sub_add_norm_sub
      (vector (step s mark (run s mark k))) (vector (step s mark (run t mark k)))
      (vector (step t mark (run t mark k)))
    rw [← vector_sub,← vector_sub,← vector_sub,step_distance s hs] at hl
    change ‖vector (run s mark (k+1)-run t mark (k+1))‖ ≤ _ at hl
    have hstep : step s mark (run t mark k) - step t mark (run t mark k) =
      sourceReflect s (phaseFlip mark (run t mark k)) - sourceReflect t (phaseFlip mark (run t mark k)) := rfl
    rw [hstep] at hl
    push_cast
    nlinarith only [hd,hl,ih]

/-- The averaged marked-event lower bound loses at most the uniform hybrid
error over the existing amplification cap. -/
theorem prepared_average_drift (s t : State X) (hs : mass s = 1) (ht : mass t = 1)
    (flag good : X → Bool) (L : ℕ) (hL : 0<L) :
    averagedEvent s flag good L ≤ averagedEvent t flag good L +
      2*(4*(L:ℝ)+1)*‖vector (s-t)‖ := by
  let e := 2*(4*(L:ℝ)+1)*‖vector (s-t)‖
  have hterm (j : ℕ) (hj : j ∈ Finset.range L) :
      markedMass good (run s flag j) ≤ markedMass good (run t flag j) + e := by
    have h := markedMass_error good (run s flag j) (run t flag j)
      (run_mass_normalized s flag hs j).le (run_mass_normalized t flag ht j).le
    have hd := prepared_run_drift s t hs ht flag j
    have hj' : (j:ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hb : (4*(j:ℝ)+1)*‖vector (s-t)‖ ≤ (4*(L:ℝ)+1)*‖vector (s-t)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hh := (abs_le.mp h).2
    dsimp [e]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  unfold averagedEvent
  have hpos : (0:ℝ)<L := by exact_mod_cast hL
  exact (div_le_div_of_nonneg_right hsum hpos.le).trans_eq (by field_simp [hpos.ne']; ring)

end
end PESS.QRACMPrepared
