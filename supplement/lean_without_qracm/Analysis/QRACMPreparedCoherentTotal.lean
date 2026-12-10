import Analysis.QRACMPreparedForwardNormalization

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-!
# Table-seeded prepared sampling with the coherent forward transform

The half recovery state is followed by the approximate forward circuit on
the residue register, including its whole workspace. The rounded factor
load acts on the resulting residue and retains those scratch registers.
Measurement uses the native binary phase-estimation circuit.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumHadamard DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open WindowCappedPivot WindowCappedTables WindowCappedHalves ModularBranchLaw
open PaperWindowHalves PaperWindowRecovery PaperWindowValidated

noncomputable section

local instance coherentTotalBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

section
variable {U V A : Type} [Fintype U] [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] {b : ℕ}
variable (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b) (nr : V → BitVec b)
variable (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)

def beforeForward (ell : ℕ) : State (Half q × RecoveryWorkspace A ell b) :=
  recovery (validated a c nl nr rl rr) (20*(ell+1)) (QRACMTotalPreparation.initialWord a c nl nr ell)

theorem beforeForward_mass (hl : Function.Injective nl) (hr : Function.Injective nr) (ell : ℕ) :
    mass (beforeForward a c nl nr rl rr ell) = 1 := by
  rw [beforeForward, Unitary.mass_preserved]
  exact QRACMTotalPreparation.initialWord_mass a c nl nr hl hr ell

theorem beforeForward_eq (hl : Function.Injective a) (hr : Function.Injective c) (ell : ℕ) :
    liftLeft halfFourier (beforeForward a c nl nr rl rr ell) = recoveredFrequency a c nl nr rl rr ell :=
  QRACMTotalPreparation.frequency_eq a c nl nr rl rr hl hr ell

end

variable (left right : List ℕ) (dl dr : ℕ)

def coherentRoundedPerSeed (hq : q ≤ 2 ^ (left.length + right.length))
    (t : RoundedSeeds left right dl dr) (B : ℝ) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let v := beforeForward a b nl nr rl rr (ell+2)
  let p := factorPrecision ell
  let source := forwardPrepared ell (3*(ell+2)) v
  let u := numericFrequency a b (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) B source
  have hn : mass u = 1 := by
    rw [numericFrequency_mass, forwardPrepared_mass _ _ hq]
    exact beforeForward_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+2)
  nativeSampleLaw (readoutBits q) u (preparedCap (Fintype.card (Word right))) hn (preparedCap_pos _)

def coherentRoundedSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) : Law (Option (ZMod q)) :=
  bindLaw (QRACMNativeTableSeed.tape left right dl dr hl hr (left.length + right.length + 1))
    (fun t => coherentRoundedPerSeed left right dl dr hq t B)

theorem coherentRoundedSampler_success (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 1 ≤ B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (99 : ℝ) / 2000 ≤
      ∑ r : ZMod q, if collision (key left q) (key right q) r then
        (coherentRoundedSampler left right dl dr hl hr hQ B).weight (some r) else 0 := by
  classical
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := lread left right dl dr q
  let rr := rread left right dl dr q
  let Q := tapeLaw (pairLaw left right dl dr hl hr) (ell+1)
  let good (t : RoundedSeeds left right dl dr) :=
    error a b nl nr rl rr t (ell+2) ≤ (1/64 : ℝ) ^ (ell+2)
  let trial (t : RoundedSeeds left right dl dr) :=
    ∑ r, if collision a b r then (coherentRoundedPerSeed left right dl dr hQ t B).weight (some r) else 0
  have hgood : (99 : ℝ) / 100 ≤ Q.mass good := by
    apply le_trans _ (coherent_pivot left right dl dr q nl nr hl hr il ir ell (ell+2))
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
  have hpoint (t : RoundedSeeds left right dl dr) :
      (1 : ℝ) / 20 * (if good t then 1 else 0) ≤ trial t := by
    by_cases ht : good t
    · simp only [ht, ite_true, mul_one]
      let v := beforeForward a b nl nr (readAt rl t) (readAt rr t) (ell+2)
      let w := cleanWorkspace (Fin (ell+1) × Addresses left right dl dr q) (ell+2) ell
      let p := factorPrecision ell
      let source := forwardPrepared ell (3*(ell+2)) v
      let L := preparedCap (Fintype.card (Word right))
      have hn : mass v = 1 := beforeForward_mass a b nl nr (readAt rl t) (readAt rr t)
        (wordName_injective left ell (by dsimp only [ell]; omega))
        (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+2)
      have hp : mass source = 1 := (forwardPrepared_mass ell (3*(ell+2)) hQ v).trans hn
      have he : mass (liftLeft halfFourier v - idealInput a b w) ≤ (1/64 : ℝ) ^ (ell+2) := by
        rw [beforeForward_eq a b nl nr (readAt rl t) (readAt rr t) il ir]
        exact ht
      have hw : mass (cleanFourierScratch ell (3*(ell+2)) w) = 1 := by
        rw [cleanFourierScratch_mass]
        exact cleanWorkspace_mass (ell+2)
      have hnume := word_numeric_probability left right il ir hUV hQ hell B hB _ hw source hp hGuess hF
        (forwardPrepared_to_ideal ell ell hQ v hn a b w he)
      have hv := native_numeric_event a b (wordDigits p left) (wordDigits p right)
        (PaperWindowFactors.bits p) B source hp L (preparedCap_pos _) (collision a b)
      have hr := (div_le_div_of_nonneg_right hnume (by norm_num : (0 : ℝ) ≤ 2)).trans hv
      simpa only [trial, coherentRoundedPerSeed, source, v, L, p, rl, rr,
        show (1 : ℝ) / 10 / 2 = 1/20 by norm_num] using hr
    · simp only [ht, ite_false, mul_zero]
      exact Finset.sum_nonneg fun r _ => by
        cases collision a b r <;> simp [(coherentRoundedPerSeed left right dl dr hQ t B).weight_nonneg]
  have H := Q.expect_mono hpoint
  rw [Q.expect_mul_const] at H
  change (1 : ℝ) / 20 * Q.mass good ≤ Q.expect trial at H
  unfold coherentRoundedSampler
  rw [QRACMNativeTableSeed.tape_eq,bind_residue_event]
  exact (mul_le_mul_of_nonneg_left hgood (by norm_num : (0 : ℝ) ≤ 1/20)).trans' (by norm_num) |>.trans H

variable (d : ℕ)

def coherentRoundedAttempt (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) : Law (Option (Witness (left++right))) :=
  sampledRecovery (q:=q) left right d hd (coherentRoundedSampler left right dl dr hl hr hq B)

theorem coherentRoundedAttempt_sound (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hd : d ≤ left.length) (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (xy : Witness (left++right))
    (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (coherentRoundedAttempt (q:=q) left right dl dr d hl hr hd hq B).weight (some xy) = 0 :=
  sampledRecovery_sound (q:=q) left right d hd _ xy bad

theorem coherentRoundedAttempt_success (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 1 ≤ B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (297 : ℝ) / 128000 ≤ success (coherentRoundedAttempt (q:=q) left right dl dr d hl hr hd hQ B) := by
  have h := coherentRoundedSampler_success left right dl dr hl hr il ir hell hUV hQ B hB hF hGuess
  have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3 / 64)
  have hc := sampledRecovery_bound (q:=q) left right d hd (coherentRoundedSampler left right dl dr hl hr hQ B)
  unfold coherentRoundedAttempt
  nlinarith only [hs,hc]

end
end PESS.QRACMPrepared
