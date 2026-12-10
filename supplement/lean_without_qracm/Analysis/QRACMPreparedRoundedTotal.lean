import Analysis.QRACMPreparedRoundedTables
import Analysis.QRACMTotalPreparation

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-!
# Rounded prepared sampling without an injectivity promise

The source is normalized for every half key. Injectivity is used only
when applying the quantitative success theorem after the half tests.
-/

namespace PESS.QRACMPrepared

open QuantumAmplification DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open WindowCappedPivot WindowCappedTables WindowCappedHalves ModularBranchLaw

noncomputable section

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

abbrev RoundedSeeds :=
  Tape (Seeds left right dl dr) (left.length + right.length + 1)

def roundedPerSeed (t : RoundedSeeds left right dl dr) (B : ℝ) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let source := QRACMTotalPreparation.frequency a b nl nr rl rr (ell+1)
  let p := factorPrecision ell
  let u := numericOutput a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B source
  have hn : mass u = 1 := by
    unfold u numericOutput
    rw [complete_mass]
    exact QRACMTotalPreparation.frequency_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+1)
  sampleLaw u (preparedCap (Fintype.card (Word right))) hn (preparedCap_pos _)

def roundedSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length) (B : ℝ) :
    Law (Option (ZMod q)) :=
  bindLaw (tapeLaw (pairLaw left right dl dr hl hr) (left.length + right.length + 1))
    (fun t => roundedPerSeed left right dl dr t B)

theorem roundedSampler_eq (hl : dl ≤ left.length) (hr : dr ≤ right.length) (B : ℝ)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q)) :
    roundedSampler left right dl dr hl hr B = roundedTableSampler left right dl dr hl hr il ir B := by
  let ell := left.length + right.length
  unfold roundedSampler roundedTableSampler
  apply congrArg (bindLaw (tapeLaw (pairLaw left right dl dr hl hr) (ell+1)))
  funext t
  have hf := QRACMTotalPreparation.frequency_eq (key left q) (key right q)
    (wordName (ws := left) ell) (wordName (ws := right) ell)
    (readAt (lread left right dl dr q) t) (readAt (rread left right dl dr q) t) il ir (ell+1)
  dsimp only [ell] at hf
  apply law_eq_of_weights
  funext o
  simp only [roundedPerSeed, roundedOnTape, sampleLaw]
  rw [hf]

end
end PESS.QRACMPrepared
