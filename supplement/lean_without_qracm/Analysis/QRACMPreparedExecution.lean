import Analysis.QRACMPreparedIdeal
import PESS.DenseAlgorithmLaw

/-!
# Measured execution of the prepared-factor sampler

The source is completed before reflection-based amplification. The measured
residue law retains the missing flag mass as failure. The success theorem
accepts the squared coherent-erasure bound proved by the table recovery
circuit.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumExcessExecution
open DenseBin DenseAlgorithmLaw PaperWindowHalves

noncomputable section

variable {q : ℕ} [NeZero q]
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

theorem absolute_to_relative {X : Type} [Fintype X] (u v : State X) (p : X → Bool)
    (ell K : ℕ) (hell : 4 ≤ ell) (hK : 0 < K) (hKsize : K ≤ 2 ^ ell)
    (hflag : 1 / (128 * (K : ℝ)) ≤ markedMass p v)
    (herr : mass (u - v) ≤ (1/64 : ℝ) ^ ell) :
    ‖vector (u - v)‖ ≤ Real.sqrt (markedMass p v) / 64 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [vector_norm_sq, div_pow, Real.sq_sqrt (markedMass_nonneg _ _)]
  have hK' : (K : ℝ) ≤ (2 : ℝ) ^ ell := by exact_mod_cast hKsize
  have hs : (1/64 : ℝ) ^ ell * (524288 * (K : ℝ)) ≤ 1 := calc
    _ ≤ (1/64 : ℝ) ^ ell * (524288 * (2 : ℝ) ^ ell) := by gcongr
    _ = 524288 * (1/32 : ℝ) ^ ell := by rw [← show (1/64 : ℝ) * 2 = 1/32 by norm_num, mul_pow]; ring
    _ ≤ 524288 * (1/32 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hell) (by norm_num)
    _ ≤ _ := by norm_num
  have hn : (0 : ℝ) < 524288 * (K : ℝ) := by positivity
  have hf := (le_div_iff₀ hn).mpr hs
  have hr := div_le_div_of_nonneg_right hflag (by norm_num : (0 : ℝ) ≤ 64 ^ 2)
  calc
    _ ≤ _ := herr
    _ ≤ 1 / (524288 * (K : ℝ)) := hf
    _ = (1 / (128 * (K : ℝ))) / 64 ^ 2 := by ring
    _ ≤ _ := hr

/-- At the right surplus scale, coherent recovery error is small enough for
the amplified sampler to reach the manuscript's ten-percent success bound. -/
theorem prepared_probability [Nonempty V] (a : U → ZMod q) (b : V → ZMod q) (B : ℝ)
    (w : State W) (hw : mass w = 1) (v : State (Half q × W)) (hv : mass v = 1)
    (ell : ℕ) (hell : 4 ≤ ell) (hsize : Fintype.card V ≤ 2 ^ ell)
    (herr : mass (v - idealInput a b w) ≤ (1/64 : ℝ) ^ ell)
    (hQ : q ≤ Fintype.card U * Fintype.card V) (hUV : Fintype.card U ≤ Fintype.card V)
    (hB : 0 < B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ)) :
    (1 : ℝ) / 10 ≤
      averagedEvent (exactOutput a b B v) flag (residueEvent (collision a b))
        (preparedCap (Fintype.card V)) := by
  let ideal := exactOutput a b B (idealInput a b w)
  let actual := exactOutput a b B v
  have hideal : 1 / (128 * (Fintype.card V : ℝ)) ≤ markedMass flag ideal :=
    ideal_flag_lower a b B w hw hQ hUV hB hF hGuess
  have hFpos : 0 < ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) := by
    exact_mod_cast (show (0 : ℝ) <
      (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) by linarith)
  have hn : mass actual = 1 := by
    unfold actual exactOutput
    rwa [complete_mass]
  have hu : markedMass flag actual ≤ 1 / 4 := by
    have H := complete_flag_upper (coefficient a b B) (coefficient_bounded a b B)
      (coefficient_clip a b B) (chooseHalf a b) v
    unfold actual exactOutput
    simpa only [hv] using H
  have H : mass (actual - ideal) ≤ (1/64 : ℝ) ^ ell := by
    unfold actual ideal exactOutput
    rwa [complete_error]
  exact prepared_event_success actual ideal flag (residueEvent (collision a b)) hn hu
    (residueEvent_flag _) (Fintype.card V) Fintype.card_pos hideal
    (ideal_collision_half a b B w hw hQ hUV hB hF hFpos)
    (absolute_to_relative actual ideal flag ell (Fintype.card V) hell Fintype.card_pos hsize hideal H)

variable (actual : State (WithFlag q W)) (L : ℕ)

def residueWeight (r : ZMod q) : ℝ :=
  averagedEvent actual flag (residueEvent (fun t => decide (t = r))) L

theorem residueWeight_nonneg (r : ZMod q) : 0 ≤ residueWeight actual L r := by
  unfold residueWeight averagedEvent
  exact div_nonneg (Finset.sum_nonneg fun _ _ => markedMass_nonneg _ _) (by positivity)

private theorem selected_residues (mark : ZMod q → Bool) (v : State (WithFlag q W)) :
    (∑ r, if mark r then markedMass (residueEvent (fun t => decide (t = r))) v else 0) =
      markedMass (residueEvent mark) v := by
  classical
  unfold markedMass
  have hite (r : ZMod q) :
      (if mark r then (∑ z, if residueEvent (fun t => decide (t = r)) z then
        Complex.normSq (v z) else 0) else 0) =
      ∑ z : WithFlag q W, if mark r then (if residueEvent (fun t => decide (t = r)) z then
        Complex.normSq (v z) else 0) else 0 := by
    cases mark r <;> simp
  simp_rw [hite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single z.1.1.2]
  · cases h : flag z <;> cases hm : mark z.1.1.2 <;> simp [residueEvent, h, hm]
  · intro r _ hne
    simp [residueEvent, Ne.symm hne]
  · simp

theorem residueWeight_event (mark : ZMod q → Bool) :
    (∑ r, if mark r then residueWeight actual L r else 0) =
      averagedEvent actual flag (residueEvent mark) L := by
  unfold residueWeight averagedEvent
  have hite (r : ZMod q) :
      (if mark r then
        (∑ j ∈ Finset.range L, markedMass (residueEvent (fun t => decide (t = r)))
          (run actual flag j)) / L else 0) =
      (∑ j ∈ Finset.range L, if mark r then markedMass (residueEvent (fun t => decide (t = r)))
          (run actual flag j) else 0) / L := by
    cases mark r <;> simp
  simp_rw [hite]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [selected_residues]

theorem residueWeight_sum : (∑ r, residueWeight actual L r) = randomizedSuccess actual flag L := by
  have h := residueWeight_event actual L (fun _ => true)
  have he : residueEvent (q := q) (W := W) (fun _ => true) = flag := by
    funext z
    simp [residueEvent]
  simpa only [ite_true, he, averagedEvent, randomizedSuccess] using h

/-- A failed flag is retained explicitly in the residue law. -/
def sampleLaw (hactual : mass actual = 1) (hL : 0 < L) : Law (Option (ZMod q)) where
  weight o := match o with
    | none => 1 - ∑ r, residueWeight actual L r
    | some r => residueWeight actual L r
  weight_nonneg o := by
    cases o with
    | none =>
      apply sub_nonneg.mpr
      rw [residueWeight_sum]
      exact randomizedSuccess_le_one _ _ hactual _ hL
    | some r => exact residueWeight_nonneg _ _ r
  weight_sum := by rw [Fintype.sum_option]; ring

/-- The measured operation list uses one preparation before the first
round, then a preparation and its inverse in each round. -/
theorem counted_amplification_calls (K j : ℕ) (hK : 0 < K) (hj : j < preparedCap K) :
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) ≤
      128 * Real.sqrt K := by
  rw [preparation_calls, inverse_preparation_calls]
  have h : j + 1 + j ≤ 2 * preparedCap K := by omega
  have hr : ((j + 1 + j : ℕ) : ℝ) ≤ 2 * (preparedCap K : ℝ) := by exact_mod_cast h
  linarith [preparedCap_bound K hK]

end
end PESS.QRACMPrepared
