import Analysis.QRACMPreparedRotation
import Analysis.QRACMPreparedAmplificationError
import Analysis.QRACMPreparedNativeReadout

/-! Lift the finite angle-controlled load over the retained workspace and
charge its actual preparation error inside the measured amplification. -/
namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumQFT QuantumHadamard QuantumStateMetric
open PaperWindowRecovery PaperWindowHalves WindowCappedPivot DenseBin

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q] {W : Type} [Fintype W]

/-- Source followed by the rounded-angle load and the same selector reset. -/
def rotatedFrequency (left right : List ℕ) (p t B : ℕ) (v : State (Half q × W)) : State (WithFlag q W) :=
  let ell := left.length+right.length
  let C := rationalAmplitude (q:=q) p (t+(ell+3)) B left right
  let U := QuantumNumericLoader.unitary t C
  let S := permutation (reset (PaperWindowCompare.choose (wordDigits p left) (wordDigits p right)))
  liftLeft (U.comp S) (appendFlag v)

theorem rotatedFrequency_mass (left right : List ℕ) (p t B : ℕ) (v : State (Half q × W)) :
    mass (rotatedFrequency left right p t B v) = mass v := by
  unfold rotatedFrequency
  rw [Unitary.mass_preserved,appendFlag_mass]

private theorem mass_liftLeft_diff {X : Type} [Fintype X] (U V : Unitary X) (v : State (X × W))
    (ε : ℝ) (h : ∀ v₀ : State X, mass (U v₀ - V v₀) ≤ ε * mass v₀) :
    mass (liftLeft U v - liftLeft V v) ≤ ε * mass v := by
  unfold mass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun z : X × W => Complex.normSq (v z)),
    Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset X))]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  simp only [Pi.sub_apply,liftLeft_apply]
  exact h (fun x => v (x,w))

/-- The actual angle-controlled unitary is close to the exact rotation at
the selected rounded coefficient on the entire retained workspace. -/
theorem rotatedFrequency_error (left right : List ℕ) (t B : ℕ) (ht : 3≤t) (hB : 0<B)
    (hq : q ≤ 2^(left.length+right.length)) (hbal : left.length≤right.length)
    (lo : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hi : B ≤ 2^(left.length+right.length+1)) (v : State (Half q × W)) :
    let p := factorPrecision (left.length+right.length)
    let exactSource := numericFrequency (key left q) (key right q) (wordDigits p left) (wordDigits p right)
      (PaperWindowFactors.bits p) B v
    ‖vector (rotatedFrequency left right p t B v - exactSource)‖ ≤ 37*(1/2:ℝ)^t*‖vector v‖ := by
  intro p exactSource
  let ell := left.length+right.length
  let C := rationalAmplitude (q:=q) p (t+(ell+3)) B left right
  let U := QuantumNumericLoader.unitary t C
  let coeff : Half q → ℂ := PaperWindowCompare.selectedAmplitude (wordDigits p left) (wordDigits p right) B
    (preparedReference p left right)
  let V := controlledLoader coeff (fun z =>
    (selected_clip (wordDigits p left) (wordDigits p right) B (preparedReference p left right) z).trans
      (by norm_num))
  let S : Unitary (Half q × Bool) :=
    permutation (reset (PaperWindowCompare.choose (wordDigits p left) (wordDigits p right)))
  let E := 37*(1/2:ℝ)^t
  let u := appendFlag v
  have H (v₀ : State (Half q × Bool)) : mass (U v₀ - V v₀) ≤ E^2 * mass v₀ := by
    have hb := preparedRotation_correct_scale left right t B ht hB hq hbal lo hi v₀
    have hb' : ‖vector (U v₀ - V v₀)‖ ≤ E*‖vector v₀‖ := hb
    have H := pow_le_pow_left₀ (norm_nonneg _) hb' 2
    rw [vector_norm_sq, mul_pow, vector_norm_sq] at H
    exact H
  have HL := mass_liftLeft_diff U V u (E^2) H
  have hU : liftLeft (U.comp S) u = liftLeft S (liftLeft U u) := by
    funext z
    rfl
  have hV : liftLeft (V.comp S) u = liftLeft S (liftLeft V u) := by
    funext z
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [vector_norm_sq, mul_pow, vector_norm_sq]
  change mass (liftLeft (U.comp S) u - liftLeft (V.comp S) u) ≤ _
  rw [hU,hV,←map_sub,Unitary.mass_preserved]
  rw [← appendFlag_mass v]
  exact HL

/-- An explicit choice of angle precision makes the discrepancy less than
one thousandth over the full capped reflection word. -/
theorem angleDrift_at_cap (ell K : ℕ) (hK : 0<K) (hsize : K ≤ 2^ell) :
    (2*(4*(preparedCap K:ℝ)+1))*(37*(1/2:ℝ)^(ell+25)) ≤ 1/1000 := by
  have hc := preparedCap_bound K hK
  have hx : (K:ℝ) ≤ (2:ℝ)^ell := by exact_mod_cast hsize
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1:ℝ) ≤ (2:ℝ)^ell := one_le_pow₀ (by norm_num)
  have hroot : Real.sqrt (K:ℝ) ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  have hcap : (preparedCap K:ℝ) ≤ 64*(2:ℝ)^ell := by linarith
  calc
    _ ≤ (2*(4*(64*(2:ℝ)^ell)+1))*(37*(1/2:ℝ)^(ell+25)) := by gcongr
    _ ≤ (2*(4*(64*(2:ℝ)^ell)+(2:ℝ)^ell))*(37*(1/2:ℝ)^(ell+25)) := by gcongr
    _ = 19018*(1/2:ℝ)^25 := by
      rw [pow_add,show (1/2:ℝ)^ell=((2:ℝ)^ell)⁻¹ by rw [one_div,inv_pow]]
      have hn : (2:ℝ)^ell ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := by norm_num

/-- Measured sampler using the rounded-angle load, the same amplification
cap, and the same native binary phase-estimation measurement. -/
def rotatedNativeLaw (left right : List ℕ) (B : ℕ) (v : State (Half q × W))
    (hv : mass v = 1) (K : ℕ) : Law (Option (ZMod q)) :=
  let ell := left.length+right.length
  let u := rotatedFrequency left right (factorPrecision ell) (ell+25) B v
  nativeSampleLaw (readoutBits q) u (preparedCap K)
    ((rotatedFrequency_mass _ _ _ _ _ _).trans hv) (preparedCap_pos K)

/-- Replacing the exact rotation retains at least 99/2000 measured event
success whenever the reference capped source has event at least 1/10. -/
theorem rotatedNativeLaw_event (left right : List ℕ) (B K : ℕ) (hB : 0<B) (hK : 0<K)
    (hq : q ≤ 2^(left.length+right.length)) (hbal : left.length≤right.length) (hSize : K ≤ 2^(left.length+right.length))
    (lo : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hi : B ≤ 2^(left.length+right.length+1)) (v : State (Half q × W)) (hv : mass v = 1)
    (mark : ZMod q → Bool)
    (success₀ : let p := factorPrecision (left.length+right.length)
      (1:ℝ)/10 ≤ averagedEvent (numericOutput (key left q) (key right q) (wordDigits p left)
        (wordDigits p right) (PaperWindowFactors.bits p) B v) flag (residueEvent mark) (preparedCap K)) :
    (99:ℝ)/2000 ≤ ∑ r, if mark r then (rotatedNativeLaw left right B v hv K).weight (some r) else 0 := by
  let ell := left.length+right.length
  let p := factorPrecision ell
  let t := ell+25
  let a := key left q
  let b := key right q
  let u := rotatedFrequency left right p t B v
  let v₀ := numericFrequency a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B v
  let L := preparedCap K
  have hu : mass (readoutQFT u) = 1 := by rw [Unitary.mass_preserved,rotatedFrequency_mass,hv]
  have hv₀ : mass (readoutQFT v₀) = 1 := by rw [Unitary.mass_preserved,numericFrequency_mass,hv]
  have hnorm : ‖vector v‖ = 1 := by
    have H := vector_norm_sq v
    rw [hv] at H
    nlinarith [norm_nonneg (vector v)]
  have hclose : ‖vector (readoutQFT v₀ - readoutQFT u)‖ ≤ 37*(1/2:ℝ)^t := by
    rw [vector_sub,norm_sub_rev,←vector_sub,QuantumApproximateExecution.unitary_distance]
    have h := rotatedFrequency_error left right t B (by unfold t; omega) hB hq hbal lo hi v
    simpa only [hnorm,mul_one] using h
  have he := prepared_average_drift (readoutQFT v₀) (readoutQFT u) hv₀ hu flag (residueEvent mark) L
    (preparedCap_pos K)
  have hd := angleDrift_at_cap ell K hK hSize
  have hLe : 2*(4*(L:ℝ)+1)*‖vector (readoutQFT v₀-readoutQFT u)‖ ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left hclose (by positivity)).trans hd
  change (1:ℝ)/10 ≤ averagedEvent (numericOutput a b (wordDigits p left)
    (wordDigits p right) (PaperWindowFactors.bits p) B v) flag (residueEvent mark) L at success₀
  rw [← numericFrequency_readout a b (wordDigits p left) (wordDigits p right)
    (PaperWindowFactors.bits p) B v] at success₀
  have ha := native_average_event (readoutBits q) u L mark (readoutBits_valid q)
  change _ ≤ ∑ r, if mark r then nativeAverage (readoutBits q) u L r else 0
  linarith only [success₀,he,hLe,ha]

end
end PESS.QRACMPrepared
