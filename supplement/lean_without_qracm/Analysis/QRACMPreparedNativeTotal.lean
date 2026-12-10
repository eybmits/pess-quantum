import Analysis.QRACMPreparedRoundedTotal
import Analysis.QRACMPreparedNativeReadout

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-!
# Native final readout in the table-seeded prepared sampler

The last inverse transform is replaced by the emitted binary phase
measurement for every randomized half-table seed, regardless of whether
its half keys are injective.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open WindowCappedPivot WindowCappedTables WindowCappedHalves ModularBranchLaw

noncomputable section

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

def nativeRoundedPerSeed (t : RoundedSeeds left right dl dr) (B : ℝ) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let source := QRACMTotalPreparation.frequency a b nl nr rl rr (ell+1)
  let p := factorPrecision ell
  let u := numericFrequency a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B source
  have hn : mass u = 1 := by
    unfold u
    rw [numericFrequency_mass]
    exact QRACMTotalPreparation.frequency_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+1)
  nativeSampleLaw (readoutBits q) u (preparedCap (Fintype.card (Word right))) hn (preparedCap_pos _)

theorem nativeRoundedPerSeed_event (t : RoundedSeeds left right dl dr) (B : ℝ)
    (mark : ZMod q → Bool) :
    (∑ r, if mark r then (roundedPerSeed left right dl dr t B).weight (some r) else 0) / 2 ≤
      ∑ r, if mark r then (nativeRoundedPerSeed left right dl dr t B).weight (some r) else 0 := by
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let source := QRACMTotalPreparation.frequency a b nl nr rl rr (ell+1)
  let p := factorPrecision ell
  let L := preparedCap (Fintype.card (Word right))
  have hn : mass source = 1 :=
    QRACMTotalPreparation.frequency_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+1)
  change (∑ r, if mark r then residueWeight
    (numericOutput a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B source) L r
    else 0) / 2 ≤ _
  rw [residueWeight_event]
  exact native_numeric_event a b (wordDigits p left) (wordDigits p right)
    (PaperWindowFactors.bits p) B source hn L (preparedCap_pos _) mark

def nativeRoundedSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length) (B : ℝ) :
    Law (Option (ZMod q)) :=
  bindLaw (tapeLaw (pairLaw left right dl dr hl hr) (left.length + right.length + 1))
    (fun t => nativeRoundedPerSeed left right dl dr t B)

theorem nativeRoundedSampler_event (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (B : ℝ) (mark : ZMod q → Bool) :
    (∑ r, if mark r then (roundedSampler left right dl dr hl hr B).weight (some r) else 0) / 2 ≤
      ∑ r, if mark r then (nativeRoundedSampler left right dl dr hl hr B).weight (some r) else 0 := by
  rw [roundedSampler, nativeRoundedSampler, bind_residue_event, bind_residue_event]
  let Q := tapeLaw (pairLaw left right dl dr hl hr) (left.length + right.length + 1)
  have H := Q.expect_mono (nativeRoundedPerSeed_event left right dl dr · B mark)
  have hmul :
      (fun t : RoundedSeeds left right dl dr =>
        (∑ r, if mark r then (roundedPerSeed left right dl dr t B).weight (some r) else 0) / 2) =
      fun t => (1/2 : ℝ) * (∑ r, if mark r then (roundedPerSeed left right dl dr t B).weight (some r) else 0) := by
    funext t
    ring
  change Q.expect (fun t => (∑ r, if mark r then
    (roundedPerSeed left right dl dr t B).weight (some r) else 0) / 2) ≤ _ at H
  rw [hmul, Q.expect_mul_const] at H
  linarith only [H]

variable (d : ℕ)

def nativeRoundedAttempt (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length) (B : ℝ) :
    Law (Option (Witness (left++right))) :=
  sampledRecovery (q:=q) left right d hd (nativeRoundedSampler left right dl dr hl hr B)

theorem nativeRoundedAttempt_sound (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hd : d ≤ left.length) (B : ℝ) (xy : Witness (left++right))
    (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (nativeRoundedAttempt (q:=q) left right dl dr d hl hr hd B).weight (some xy) = 0 :=
  sampledRecovery_sound (q:=q) left right d hd _ xy bad

theorem nativeRoundedAttempt_success (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 1 ≤ B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (297 : ℝ) / 128000 ≤ success (nativeRoundedAttempt (q:=q) left right dl dr d hl hr hd B) := by
  have h := roundedTableSampler_success left right dl dr hl hr il ir hell hUV hQ B hB hF hGuess
  have hnative := nativeRoundedSampler_event left right dl dr hl hr B (collision (key left q) (key right q))
  rw [roundedSampler_eq left right dl dr hl hr B il ir] at hnative
  have h' := (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans hnative
  have hs := mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 3 / 64)
  have hc := sampledRecovery_bound (q:=q) left right d hd (nativeRoundedSampler left right dl dr hl hr B)
  unfold nativeRoundedAttempt
  nlinarith only [hs,hc]

end
end PESS.QRACMPrepared
