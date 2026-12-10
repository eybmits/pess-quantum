import Analysis.QRACMPreparedWords

set_option maxRecDepth 8000

/-!
# Table-seeded prepared sampling with rounded factors

The word labels, compressed-table draws, coherent half erasure, rounded
factor choice, and measured residue now occur in the same execution law.
The final rotation at the rounded coefficient and each Fourier transform
remain exact operations in this circuit semantics.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open PaperWindowHalves ModularBranchLaw WindowCappedHalves WindowCappedTables

noncomputable section

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

private abbrev SeedTape :=
  Tape (Seeds left right dl dr) (left.length + right.length + 1)

def roundedOnTape (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ)
    (t : SeedTape left right dl dr) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := WindowCappedPivot.key left q
  let b := WindowCappedPivot.key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let v := recoveredFrequency a b nl nr rl rr (ell+1)
  let p := factorPrecision ell
  let u := numericOutput a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B v
  have hn : mass u = 1 := by
    unfold u numericOutput
    rw [complete_mass]
    exact recoveredFrequency_mass a b nl nr rl rr (ell+1) il ir
  sampleLaw u (preparedCap (Fintype.card (Word right))) hn (preparedCap_pos _)

def roundedTableSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ) :
    Law (Option (ZMod q)) :=
  bindLaw (tapeLaw (pairLaw left right dl dr hl hr) (left.length + right.length + 1))
    (roundedOnTape left right dl dr il ir B)

theorem roundedTableSampler_success (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q))
    (hell : 4 ≤ left.length + right.length)
    (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 1 ≤ B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (99 : ℝ) / 1000 ≤
      ∑ r : ZMod q, if collision (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) r then
        (roundedTableSampler left right dl dr hl hr il ir B).weight (some r) else 0 := by
  classical
  let ell := left.length + right.length
  let a := WindowCappedPivot.key left q
  let b := WindowCappedPivot.key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := lread left right dl dr q
  let rr := rread left right dl dr q
  let Q := tapeLaw (pairLaw left right dl dr hl hr) (ell+1)
  let good (t : SeedTape left right dl dr) := error a b nl nr rl rr t (ell+1) ≤ (1/64 : ℝ) ^ (ell+1)
  let trial (t : SeedTape left right dl dr) :=
    ∑ r, if collision a b r then (roundedOnTape left right dl dr il ir B t).weight (some r) else 0
  have hgood : (99 : ℝ) / 100 ≤ Q.mass good := by
    apply le_trans _ (coherent_pivot left right dl dr q nl nr hl hr il ir ell (ell+1))
    simp only [count_words, Nat.cast_pow, Nat.cast_ofNat]
    have hL : (2 : ℝ)^left.length ≤ 2^ell :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [ell]; omega)
    have hR : (2 : ℝ)^right.length ≤ 2^ell :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [ell]; omega)
    have hbad : ((2 : ℝ)^left.length+2^right.length)*(2/1001)^(ell+1) ≤ (4/1001 : ℝ) := calc
      _ ≤ (2*2^ell)*(2/1001)^(ell+1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (4/1001 : ℝ)*((2 : ℝ)^ell*(2/1001)^ell) := by rw [pow_succ]; ring
      _ = (4/1001 : ℝ)*(4/1001)^ell := by rw [← mul_pow]; norm_num
      _ ≤ (4/1001 : ℝ) := by
        have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 4/1001)
          (by norm_num : (4 : ℝ)/1001 ≤ 1) (n:=ell)
        linarith only [h]
    linarith only [hbad]
  have hpoint (t : SeedTape left right dl dr) :
      (1 : ℝ) / 10 * (if good t then 1 else 0) ≤ trial t := by
    by_cases ht : good t
    · simp only [ht, ite_true, mul_one]
      let v := recoveredFrequency a b nl nr (readAt rl t) (readAt rr t) (ell+1)
      let w := cleanWorkspace (Fin (ell+1) × Addresses left right dl dr q) (ell+1) ell
      let p := factorPrecision ell
      change _ ≤ ∑ r, if collision a b r then residueWeight
        (numericOutput a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B v)
        (preparedCap (Fintype.card (Word right))) r else 0
      rw [residueWeight_event]
      exact word_numeric_probability left right il ir hUV hQ hell B hB w
        (cleanWorkspace_mass (A := Fin (ell+1) × Addresses left right dl dr q) (b := ell) (ell+1)) v
        (recoveredFrequency_mass a b nl nr (readAt rl t) (readAt rr t) (ell+1) il ir)
        hGuess hF ht
    · simp only [ht, ite_false, mul_zero]
      exact Finset.sum_nonneg fun r _ => by
        cases collision a b r <;> simp [(roundedOnTape left right dl dr il ir B t).weight_nonneg]
  have H := Q.expect_mono hpoint
  rw [Q.expect_mul_const] at H
  change (1 : ℝ) / 10 * Q.mass good ≤ Q.expect trial at H
  unfold roundedTableSampler
  rw [bind_residue_event]
  change (99 : ℝ) / 1000 ≤ Q.expect trial
  linarith

variable (d : ℕ)

def roundedTableAttempt (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ) :
    Law (Option (Witness (left++right))) :=
  sampledRecovery left right d hd (roundedTableSampler left right dl dr hl hr il ir B)

theorem roundedTableAttempt_sound (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ)
    (xy : Witness (left++right)) (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (roundedTableAttempt left right dl dr d hl hr hd il ir B).weight (some xy) = 0 :=
  sampledRecovery_sound left right d hd _ xy bad

theorem roundedTableAttempt_success (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 1 ≤ B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (297 : ℝ) / 64000 ≤ success (roundedTableAttempt left right dl dr d hl hr hd il ir B) := by
  have h := roundedTableSampler_success left right dl dr hl hr il ir hell hUV hQ B hB hF hGuess
  have hc := sampledRecovery_bound left right d hd (roundedTableSampler left right dl dr hl hr il ir B)
  have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3 / 64)
  unfold roundedTableAttempt
  nlinarith only [hs,hc]

end
end PESS.QRACMPrepared
