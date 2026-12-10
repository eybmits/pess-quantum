import Analysis.QRACMPreparedSource

/-!
# Prepared-factor probability for the exact load and Fourier operations

A controlled decoder may have nonzero coherent erasure error. The exact
factor loader, label reset, inverse Fourier transform, and Grover run
process the state that this decoder actually prepares.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumHadamard QuantumStateMetric
open PaperWindowHalves PaperWindowRecovery PaperWindowSearchCircuit

noncomputable section

variable {q : ℕ} [NeZero q]
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def idealInput (a : U → ZMod q) (b : V → ZMod q) (w : State W) : State (Half q × W) :=
  separate (fun z => before a b (z,false)) w

theorem coefficient_clip (a : U → ZMod q) (b : V → ZMod q) (B : ℝ) (z : Half q) :
    Complex.normSq (coefficient a b B z) ≤ 1 / 4 := by
  unfold coefficient
  split
  · exact clip_normSq _
  · norm_num

def exactOutput (a : U → ZMod q) (b : V → ZMod q) (B : ℝ) (v : State (Half q × W)) :
    State (WithFlag q W) :=
  complete (coefficient a b B) (coefficient_bounded a b B) (chooseHalf a b) v

private theorem exact_factor (a : U → ZMod q) (b : V → ZMod q) (B : ℝ) (w : State W) :
    exactOutput a b B (idealInput a b w) =
      separate (measureQFT (afterReset a b B)) w := by
  funext z
  rw [exactOutput, complete, liftLeft_apply]
  have hslice : (fun t => appendFlag (idealInput a b w) (t,z.2)) = w z.2 • before a b := by
    funext t
    cases ht : t.2 <;> simp [appendFlag, idealInput, separate, before, ht, mul_comm]
  rw [hslice]
  change ((coefficientUnitary (coefficient a b B) (coefficient_bounded a b B)
    (chooseHalf a b)).toLinearEquiv (w z.2 • before a b)) z.1 = _
  rw [map_smul]
  change w z.2 * measureQFT (afterReset a b B) z.1 =
    measureQFT (afterReset a b B) z.1 * w z.2
  exact mul_comm _ _

private theorem reference_residue (a : U → ZMod q) (b : V → ZMod q) (B : ℝ)
    (w : State W) (hw : mass w = 1) (mark : ZMod q → Bool) :
    markedMass (residueEvent mark) (exactOutput a b B (idealInput a b w)) =
      ∑ j : Bool, ∑ k : ZMod q, if mark k then
        Complex.normSq (measureQFT (afterReset a b B) ((j,k),true)) else 0 := by
  rw [residueEvent_sum, exact_factor]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  cases hm : mark k with
  | false => simp
  | true =>
    simp only [separate, ite_true, Complex.normSq_mul, ← Finset.mul_sum]
    rw [show (∑ z : W, Complex.normSq (w z)) = 1 from hw, mul_one]

variable [Nonempty V]

def collision (a : U → ZMod q) (b : V → ZMod q) (r : ZMod q) : Bool :=
  decide (2 ≤ ExcessFourier.multiplicity (combined a b) r)

theorem ideal_flag_lower (a : U → ZMod q) (b : V → ZMod q) (B : ℝ)
    (w : State W) (hw : mass w = 1) (hQ : q ≤ Fintype.card U * Fintype.card V)
    (hUV : Fintype.card U ≤ Fintype.card V) (hB : 0 < B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ)) :
    1 / (128 * (Fintype.card V : ℝ)) ≤
      markedMass flag (exactOutput a b B (idealInput a b w)) := by
  have he : flag (q := q) (W := W) = residueEvent (fun _ : ZMod q => true) := by
    funext z
    simp [residueEvent]
  rw [he, reference_residue a b B w hw]
  simp only [ite_true, Fintype.sum_bool]
  have hpres (j : Bool) : (∑ k : ZMod q,
      Complex.normSq (measureQFT (afterReset a b B) ((j,k),true))) =
      ∑ k : ZMod q, Complex.normSq (afterReset a b B ((j,k),true)) := by
    simp_rw [measureQFT_apply]
    exact inverseQFT_mass _
  rw [hpres true, hpres false]
  simp only [(reset_flag a b B _).1, (reset_flag a b B _).2, Complex.normSq_zero,
    Finset.sum_const_zero, zero_add]
  exact flag_mass a b hQ hUV B hB hF hGuess

private def profileMultiplier (U V : Type) [Fintype U] [Fintype V] (q : ℕ) (B : ℝ) : ℂ :=
  (Real.sqrt q : ℂ) / ((4 * Real.sqrt (2*B) *
    Real.sqrt ((q : ℝ) * ((Fintype.card U : ℝ) + Fintype.card V)) : ℝ) : ℂ)

private theorem reference_profile (a : U → ZMod q) (b : V → ZMod q) (B : ℝ)
    (w : State W) (hw : mass w = 1) (hQ : q ≤ Fintype.card U * Fintype.card V)
    (hUV : Fintype.card U ≤ Fintype.card V) (hB : 0 < B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (mark : ZMod q → Bool) :
    markedMass (residueEvent mark) (exactOutput a b B (idealInput a b w)) =
      Complex.normSq (profileMultiplier U V q B) *
        markedMass mark (ExcessFourier.excessProfile (combined a b)) := by
  rw [reference_residue a b B w hw]
  have ha (k : ZMod q) : measureQFT (afterReset a b B) ((false,k),true) =
      profileMultiplier U V q B * ExcessFourier.excessProfile (combined a b) k := by
    rw [measureQFT_apply]
    exact congrFun (measured_amplitude a b hQ hUV B hB hF) k
  have hb (k : ZMod q) : measureQFT (afterReset a b B) ((true,k),true) = 0 := by
    rw [measureQFT_apply]
    have hz : (fun t => afterReset a b B ((true,t),true)) = 0 := by
      funext t
      exact (reset_flag a b B t).2
    rw [hz]
    exact congrFun (QuantumQFT.inverseFourierUnitary (q := q)).toLinearEquiv.map_zero k
  simp only [Fintype.sum_bool, ha, hb, Complex.normSq_zero, ite_self,
    Finset.sum_const_zero, zero_add, markedMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases mark k <;> simp [Complex.normSq_mul]

theorem ideal_collision_half (a : U → ZMod q) (b : V → ZMod q) (B : ℝ)
    (w : State W) (hw : mass w = 1) (hQ : q ≤ Fintype.card U * Fintype.card V)
    (hUV : Fintype.card U ≤ Fintype.card V) (hB : 0 < B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B)
    (hFpos : 0 < ExcessProfile.excess (ExcessFourier.multiplicity (combined a b))) :
    markedMass flag (exactOutput a b B (idealInput a b w)) / 2 ≤
      markedMass (residueEvent (collision a b)) (exactOutput a b B (idealInput a b w)) := by
  have he : flag (q := q) (W := W) = residueEvent (fun _ : ZMod q => true) := by
    funext z
    simp [residueEvent]
  rw [he, reference_profile a b B w hw hQ hUV hB hF, reference_profile a b B w hw hQ hUV hB hF]
  let g := combined a b
  let c := Complex.normSq (profileMultiplier U V q B)
  have hc : 0 ≤ c := Complex.normSq_nonneg _
  have hQ' : q ≤ Fintype.card (U × V) := by simpa [Fintype.card_prod] using hQ
  have h := IdealSampler.collision_ratio_at_least_half g hQ' hFpos
  have epos := IdealSampler.profileEnergy_pos g hFpos
  change (0 : ℝ) < ∑ r : ZMod q, Complex.normSq (ExcessFourier.excessProfile g r) at epos
  have h' := (le_div_iff₀ epos).mp h
  have hm := mul_le_mul_of_nonneg_left h' hc
  change c * markedMass (fun _ => true) (ExcessFourier.excessProfile g) / 2 ≤
    c * markedMass (collision a b) (ExcessFourier.excessProfile g)
  simpa only [markedMass, collision, g, ite_true, decide_eq_true_eq, mul_div_assoc, div_mul_eq_mul_div,
    one_mul, mul_assoc] using hm

end
end PESS.QRACMPrepared
