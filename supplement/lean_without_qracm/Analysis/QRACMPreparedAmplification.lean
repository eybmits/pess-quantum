import PESS.QuantumStateMetric
import PESS.QuantumExcessExecution

/-!
# Amplification with imperfect prepared factors

The amplification reflects about the state actually prepared. The reference
state provides only the initial flag and collision masses. A separate
collision event refines the flag event.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumStateMetric

noncomputable section

variable {X : Type} [Fintype X]

private theorem projected_norm (mark : X → Bool) (v : State X) :
    ‖project mark (vector v)‖ = Real.sqrt (markedMass mark v) := by
  have h := project_norm_sq mark (vector v)
  change ‖project mark (vector v)‖ ^ 2 = markedMass mark v at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private theorem event_norm_distance (mark : X → Bool) (u v : State X) :
    |Real.sqrt (markedMass mark u) - Real.sqrt (markedMass mark v)| ≤ ‖vector (u - v)‖ := by
  rw [← projected_norm, ← projected_norm]
  calc
    _ ≤ ‖project mark (vector u) - project mark (vector v)‖ :=
      abs_norm_sub_norm_le _ _
    _ ≤ _ := by
      rw [← project_sub, ← vector_sub]
      exact project_norm_le _ _

/-- A relative preparation error of at most one sixty-fourth preserves at
least half of the ideal flag mass, and at least two fifths of the actual
flagged mass is on the successful outcomes. -/
theorem relative_event_masses (flag good : X → Bool) (actual ideal : State X)
    (hideal : markedMass flag ideal / 2 ≤ markedMass good ideal)
    (herr : ‖vector (actual - ideal)‖ ≤ Real.sqrt (markedMass flag ideal) / 64) :
    markedMass flag ideal / 2 ≤ markedMass flag actual ∧
      (2 : ℝ) / 5 * markedMass flag actual ≤ markedMass good actual := by
  let F := Real.sqrt (markedMass flag ideal)
  let A := Real.sqrt (markedMass flag actual)
  let G := Real.sqrt (markedMass good ideal)
  let C := Real.sqrt (markedMass good actual)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hFs : F ^ 2 = markedMass flag ideal := Real.sq_sqrt (markedMass_nonneg _ _)
  have hAs : A ^ 2 = markedMass flag actual := Real.sq_sqrt (markedMass_nonneg _ _)
  have hGs : G ^ 2 = markedMass good ideal := Real.sq_sqrt (markedMass_nonneg _ _)
  have hCs : C ^ 2 = markedMass good actual := Real.sq_sqrt (markedMass_nonneg _ _)
  have hflag : |A - F| ≤ F / 64 := (event_norm_distance flag actual ideal).trans herr
  have hgood : |C - G| ≤ F / 64 := (event_norm_distance good actual ideal).trans herr
  have hlo : (63 : ℝ) / 64 * F ≤ A := by linarith [(abs_le.mp hflag).1]
  have hhi : A ≤ (65 : ℝ) / 64 * F := by linarith [(abs_le.mp hflag).2]
  have hGi : (7 : ℝ) / 10 * F ≤ G := by
    apply (sq_le_sq₀ (by positivity) hG).mp
    rw [← hGs, ← hFs] at hideal
    nlinarith only [hideal, sq_nonneg F]
  have hClo : ((7 : ℝ) / 10 - 1 / 64) * F ≤ C := by linarith [(abs_le.mp hgood).1]
  have hAl := pow_le_pow_left₀ (by positivity : 0 ≤ (63 : ℝ) / 64 * F) hlo 2
  have hAu := pow_le_pow_left₀ hA hhi 2
  have hCl := pow_le_pow_left₀ (by positivity : 0 ≤ ((7 : ℝ) / 10 - 1 / 64) * F) hClo 2
  rw [← hFs, ← hAs, ← hCs]
  constructor
  · nlinarith only [hAl, sq_nonneg F]
  · nlinarith only [hAu, hCl, sq_nonneg F]

/-- Probability of the success event under the literal uniform cap law.
The Grover reflection uses the flag, while the measurement may impose
another condition on the flagged states. -/
def averagedEvent (actual : State X) (flag good : X → Bool) (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, markedMass good (run actual flag j)) / L

private theorem same_scaling (actual : State X) (flag good : X → Bool)
    (hnorm : mass actual = 1) (hp0 : 0 < markedMass flag actual)
    (hp1 : markedMass flag actual < 1) (hsub : ∀ x, good x = true → flag x = true) (j : ℕ) :
    let scale : ℂ := ((Real.sin (((2 : ℝ) * j + 1) * sourceAngle actual flag) /
      Real.sqrt (markedMass flag actual) : ℝ) : ℂ)
    markedMass good (run actual flag j) = Complex.normSq scale * markedMass good actual := by
  intro scale
  unfold markedMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : good x with
  | false => simp
  | true =>
    simp only [ite_true]
    rw [run_marked_amplitude actual flag hnorm hp0 hp1 j x (hsub x hx), Complex.normSq_mul]

/-- Amplification increases the flagged and successful components by the
same factor. -/
theorem averaged_event_fraction (actual : State X) (flag good : X → Bool)
    (hnorm : mass actual = 1) (hp0 : 0 < markedMass flag actual)
    (hp1 : markedMass flag actual < 1) (hsub : ∀ x, good x = true → flag x = true)
    (c : ℝ) (hc : c * markedMass flag actual ≤ markedMass good actual) (L : ℕ) :
    c * randomizedSuccess actual flag L ≤ averagedEvent actual flag good L := by
  unfold randomizedSuccess averagedEvent
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  rw [same_scaling actual flag good hnorm hp0 hp1 hsub j,
    same_scaling actual flag flag hnorm hp0 hp1 (fun _ hx => hx) j]
  have h := mul_le_mul_of_nonneg_left hc (Complex.normSq_nonneg
    ((Real.sin (((2 : ℝ) * j + 1) * sourceAngle actual flag) /
      Real.sqrt (markedMass flag actual) : ℝ) : ℂ))
  simpa only [mul_left_comm] using h

/-- A power-of-two cap depends only on the larger half, independent of the
guess for the total surplus. -/
def preparedCap (K : ℕ) : ℕ := naturalIterationCap (4 * K)

theorem preparedCap_pos (K : ℕ) : 0 < preparedCap K := by
  unfold preparedCap naturalIterationCap
  positivity

theorem preparedCap_bound (K : ℕ) (hK : 0 < K) :
    (preparedCap K : ℝ) ≤ 64 * Real.sqrt K := by
  have h := naturalIterationCap_bound (4 * K) (by positivity)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  norm_num at h
  unfold preparedCap
  linarith

/-- Constant success of the measured amplification of the actual state. -/
theorem prepared_event_success (actual ideal : State X) (flag good : X → Bool)
    (hnorm : mass actual = 1) (hupper : markedMass flag actual ≤ 1 / 4)
    (hsub : ∀ x, good x = true → flag x = true)
    (K : ℕ) (hK : 0 < K)
    (hidealFlag : 1 / (128 * (K : ℝ)) ≤ markedMass flag ideal)
    (hidealGood : markedMass flag ideal / 2 ≤ markedMass good ideal)
    (herr : ‖vector (actual - ideal)‖ ≤ Real.sqrt (markedMass flag ideal) / 64) :
    (1 : ℝ) / 10 ≤ averagedEvent actual flag good (preparedCap K) := by
  have h := relative_event_masses flag good actual ideal hidealGood herr
  have hlo : 1 / (256 * (K : ℝ)) ≤ markedMass flag actual := by
    have H := div_le_div_of_nonneg_right hidealFlag (by norm_num : (0 : ℝ) ≤ 2)
    apply le_trans _ (H.trans h.1)
    apply le_of_eq
    ring
  have hL : 1 ≤ (preparedCap K : ℝ) * Real.sqrt (3 * (1 / (256 * (K : ℝ)))) := by
    have H := naturalIterationCap_valid (4 * K) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at H
    rw [show (64 : ℝ) * (4 * K) = 256 * K by ring] at H
    exact H
  have hbase := randomized_source_cap actual flag hnorm (1 / (256 * (K : ℝ)))
    (preparedCap K) (by positivity) hlo hupper hL
  have hpositive : 0 < markedMass flag actual :=
    (by positivity : 0 < 1 / (256 * (K : ℝ))).trans_le hlo
  have hlt : markedMass flag actual < 1 := hupper.trans_lt (by norm_num)
  have htotal := averaged_event_fraction actual flag good hnorm hpositive hlt hsub (2/5) h.2
    (preparedCap K)
  linarith

end
end PESS.QRACMPrepared
