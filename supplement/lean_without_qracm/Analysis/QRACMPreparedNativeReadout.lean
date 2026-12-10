import Analysis.QRACMPreparedNumeric
import PESS.QuantumMeasuredCollision
import PESS.NumericSamplerResources

/-!
# Native measured readout of the prepared-factor state

The exact inverse transform commutes with the flag oracle, so it can be
moved after amplification. The measured native binary phase-estimation
circuit then replaces that final inverse transform at a factor-two loss
in event probability. The forward transform used to prepare a factor is
separate.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumHadamard
open QuantumNativeMeasurement DenseBin

noncomputable section

variable {q : ℕ} [NeZero q] {W : Type} [Fintype W]

def readoutQFT : Unitary (WithFlag q W) := liftLeft measureQFT

private theorem readoutQFT_apply (v : State (WithFlag q W)) (j : Bool)
    (k : ZMod q) (f : Bool) (w : W) :
    readoutQFT v (((j,k),f),w) = inverseQFT (fun t => v (((j,t),f),w)) k := by
  rw [readoutQFT, liftLeft_apply, measureQFT_apply]

private theorem readout_phase (v : State (WithFlag q W)) :
    phaseFlip flag (readoutQFT v) = readoutQFT (phaseFlip flag v) := by
  funext z
  rcases z with ⟨⟨⟨j,k⟩,f⟩,w⟩
  let F : Unitary (ZMod q) := QuantumQFT.inverseFourierUnitary
  let slice := fun t : ZMod q => v (((j,t),f),w)
  rw [phaseFlip, readoutQFT_apply, readoutQFT_apply]
  cases f with
  | false => rfl
  | true =>
    have h : (fun t : ZMod q => phaseFlip flag v (((j,t),true),w)) = -slice := rfl
    rw [h]
    exact (congrFun (F.toLinearEquiv.map_neg slice) k).symm

private theorem reflect_change_basis {X : Type} [Fintype X] (F : Unitary X) (s v : State X) :
    sourceReflect (F s) (F v) = F (sourceReflect s v) := by
  rw [sourceReflect_eq, sourceReflect_eq, F.preserves_overlap]
  rw [map_sub, map_smul]

theorem readout_after_amplification (v : State (WithFlag q W)) (j : ℕ) :
    run (readoutQFT v) flag j = readoutQFT (run v flag j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, run, ih, step, step, readout_phase, reflect_change_basis]

private def slice (v : State (WithFlag q W)) (j : Bool) (w : W) : State (ZMod q) :=
  fun k => v (((j,k),true),w)

def nativeReadoutWeight (m : ℕ) (v : State (WithFlag q W)) (r : ZMod q) : ℝ :=
  ∑ j : Bool, ∑ w : W, QuantumNativeMeasurement.decodedWeight m (slice v j w) r

private theorem nativeReadoutWeight_nonneg (m : ℕ) (v : State (WithFlag q W)) (r : ZMod q) :
    0 ≤ nativeReadoutWeight m v r := by
  unfold nativeReadoutWeight
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => by
    rw [QuantumNativeMeasurement.decodedWeight_refines]
    exact QuantumPhaseBounds.decodedWeight_nonneg _ _

private theorem native_readout_event (m : ℕ) (v : State (WithFlag q W)) (mark : ZMod q → Bool)
    (hm : 2 * q ^ 2 ≤ 2 ^ m) :
    markedMass (residueEvent mark) (readoutQFT v) / 2 ≤
      ∑ r, if mark r then nativeReadoutWeight m v r else 0 := by
  rw [residueEvent_sum]
  unfold nativeReadoutWeight
  have hleft :
      (∑ j : Bool, ∑ k : ZMod q, ∑ w : W, if mark k then
        Complex.normSq (readoutQFT v (((j,k),true),w)) else 0) / 2 =
      ∑ j : Bool, ∑ w : W, markedMass mark (inverseQFT (slice v j w)) / 2 := by
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    unfold markedMass
    simp only [readoutQFT_apply, Finset.sum_div]
    rfl
  rw [hleft]
  have hite (r : ZMod q) :
      (if mark r then (∑ j : Bool, ∑ w : W,
        QuantumNativeMeasurement.decodedWeight m (slice v j w) r) else 0) =
      ∑ j : Bool, ∑ w : W, if mark r then
        QuantumNativeMeasurement.decodedWeight m (slice v j w) r else 0 := by
    cases mark r <;> simp
  simp_rw [hite]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))]
  exact Finset.sum_le_sum fun w _ => QuantumNativeMeasurement.decodedEvent_half _ _ _ hm

def nativeAverage (m : ℕ) (actual : State (WithFlag q W)) (L : ℕ) (r : ZMod q) : ℝ :=
  (∑ j ∈ Finset.range L, nativeReadoutWeight m (run actual flag j) r) / L

theorem native_average_event (m : ℕ) (actual : State (WithFlag q W)) (L : ℕ)
    (mark : ZMod q → Bool) (hm : 2*q^2 ≤ 2^m) :
    averagedEvent (readoutQFT actual) flag (residueEvent mark) L / 2 ≤
      ∑ r, if mark r then nativeAverage m actual L r else 0 := by
  unfold averagedEvent nativeAverage
  have hite (r : ZMod q) :
      (if mark r then (∑ j ∈ Finset.range L, nativeReadoutWeight m (run actual flag j) r) / L else 0) =
      (∑ j ∈ Finset.range L, if mark r then nativeReadoutWeight m (run actual flag j) r else 0) / L := by
    cases mark r <;> simp
  simp_rw [hite, ← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))]
  rw [div_right_comm, Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  rw [readout_after_amplification]
  exact native_readout_event m _ mark hm

private theorem nativeReadoutWeight_sum (m : ℕ) (v : State (WithFlag q W)) :
    (∑ r, nativeReadoutWeight m v r) = markedMass flag v := by
  have he : flag (q := q) (W := W) = residueEvent (fun _ : ZMod q => true) := by
    funext z
    simp [residueEvent]
  rw [he, residueEvent_sum]
  unfold nativeReadoutWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [decodedWeight_sum]
  simp only [ite_true, mass, slice]
  exact Finset.sum_comm

theorem nativeAverage_sum (m : ℕ) (v : State (WithFlag q W)) (L : ℕ) :
    (∑ r, nativeAverage m v L r) = randomizedSuccess v flag L := by
  unfold nativeAverage randomizedSuccess
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [nativeReadoutWeight_sum]

def nativeSampleLaw (m : ℕ) (v : State (WithFlag q W)) (L : ℕ) (hv : mass v = 1)
    (hL : 0 < L) : Law (Option (ZMod q)) where
  weight o := match o with
    | none => 1 - ∑ r, nativeAverage m v L r
    | some r => nativeAverage m v L r
  weight_nonneg o := by
    cases o with
    | none =>
      apply sub_nonneg.mpr
      rw [nativeAverage_sum]
      exact randomizedSuccess_le_one _ _ hv _ hL
    | some r =>
      unfold nativeAverage
      exact div_nonneg (Finset.sum_nonneg fun _ _ => nativeReadoutWeight_nonneg _ _ _) (by positivity)
  weight_sum := by rw [Fintype.sum_option]; ring

variable {U V : Type} [Fintype U] [Fintype V]

/-- Load the rounded coefficient and reset the half label in frequency
space. No inverse q-transform is performed in this preparation. -/
def numericFrequency (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B : ℝ)
    (v : State (Half q × W)) : State (WithFlag q W) :=
  let f := PaperWindowCompare.approxLoad a b l r bits
  let c := PaperWindowCompare.selectedAmplitude l r B f
  let loader := controlledLoader c (fun z => (selected_clip l r B f z).trans (by norm_num))
  liftLeft (loader.comp (PaperWindowRecovery.permutation (PaperWindowHalves.reset (PaperWindowCompare.choose l r))))
    (appendFlag v)

theorem numericFrequency_mass (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B : ℝ)
    (v : State (Half q × W)) : mass (numericFrequency a b l r bits B v) = mass v := by
  unfold numericFrequency
  rw [Unitary.mass_preserved, appendFlag_mass]

theorem numericFrequency_readout (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B : ℝ)
    (v : State (Half q × W)) :
    readoutQFT (numericFrequency a b l r bits B v) = numericOutput a b l r bits B v := by
  rfl

/-- Phase precision is selected from the modulus only. -/
def readoutBits (q : ℕ) : ℕ := QuantumSourceCircuit.indexBits (2 * q ^ 2)

theorem readoutBits_valid (q : ℕ) [NeZero q] : 2 * q ^ 2 ≤ 2 ^ readoutBits q := by
  rw [readoutBits, QuantumSourceCircuit.indexBits_dimension]
  exact (QuantumMeasuredCollision.timeDimension_bounds q).1

/-- Ledger for the binary phase-measurement circuit and its time/data
registers. This is incurred once at readout, after all amplification rounds. -/
theorem native_readout_cost (q n : ℕ) [NeZero q] (hq : q ≤ 2 ^ n) :
    let m := readoutBits q
    let fits : q ≤ 2 ^ m := NumericSamplerResources.timeBits_valid q
    QuantumNativeMeasurement.executionCircuit (q := q) m =
        QuantumNativeShift.nativePhaseCircuit q m fits ∧
      NumericSamplerResources.phaseGateCount q m fits ≤ 6009 * (2*n+2)^3 ∧
      QuantumNativeShift.interfaceWidth m ≤ 4*n+2 := by
  intro m fits
  have hm : m ≤ 2*n+1 := NumericSamplerResources.timeBits_le q n (NeZero.pos q) hq
  refine ⟨QuantumNativeMeasurement.executionCircuit_native m fits, ?_, ?_⟩
  · exact (NumericSamplerResources.phaseGateCount_bound q m fits).trans
      (Nat.mul_le_mul_left 6009 (Nat.pow_le_pow_left (by omega) 3))
  · rw [QuantumNativeShift.qubit_count]
    omega

/-- Replace the exact final inverse transform by the native binary
measurement in the rounded-factor sampler. -/
theorem native_numeric_event (a : U → ZMod q) (b : V → ZMod q)
    (l r : ZMod q → PaperWindowCompare.Pair) (bits : ℕ) (B : ℝ)
    (v : State (Half q × W)) (hv : mass v = 1) (L : ℕ) (hL : 0 < L)
    (mark : ZMod q → Bool) :
    averagedEvent (numericOutput a b l r bits B v) flag (residueEvent mark) L / 2 ≤
      ∑ r₀, if mark r₀ then
        (nativeSampleLaw (readoutBits q) (numericFrequency a b l r bits B v) L
          ((numericFrequency_mass a b l r bits B v).trans hv) hL).weight (some r₀) else 0 := by
  rw [← numericFrequency_readout]
  exact native_average_event (readoutBits q) _ L mark (readoutBits_valid q)

end
end PESS.QRACMPrepared
