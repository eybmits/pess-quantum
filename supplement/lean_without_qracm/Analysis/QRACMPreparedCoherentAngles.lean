import Analysis.QRACMPreparedCoherentTotal
import Analysis.QRACMPreparedAngleReadout

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-! Prepared half recovery, coherent forward transform, finite angle load,
and native measured sample in the same table-seeded execution law. -/
namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumHadamard DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open WindowCappedPivot WindowCappedTables WindowCappedHalves ModularBranchLaw
open PaperWindowHalves PaperWindowRecovery PaperWindowValidated

noncomputable section

local instance coherentAngleBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

def coherentAnglePerSeed (hq : q ≤ 2 ^ (left.length + right.length))
    (t : RoundedSeeds left right dl dr) (B : ℕ) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws := left) ell
  let nr := wordName (ws := right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let v := beforeForward a b nl nr rl rr (ell+2)
  let source := forwardPrepared ell (3*(ell+2)) v
  have hn : mass source = 1 := by
    rw [forwardPrepared_mass _ _ hq]
    exact beforeForward_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+2)
  rotatedNativeLaw left right B source hn (Fintype.card (Word right))

def coherentAngleSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) : Law (Option (ZMod q)) :=
  bindLaw (QRACMNativeTableSeed.tape left right dl dr hl hr (left.length + right.length + 1))
    (fun t => coherentAnglePerSeed left right dl dr hq t B)

theorem coherentAngleSampler_success (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) (hB : 0 < B)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hGuess : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right))) :
    (9801 : ℝ) / 200000 ≤
      ∑ r : ZMod q, if collision (key left q) (key right q) r then
        (coherentAngleSampler left right dl dr hl hr hQ B).weight (some r) else 0 := by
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
    ∑ r, if collision a b r then (coherentAnglePerSeed left right dl dr hQ t B).weight (some r) else 0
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
  have hBhi : B ≤ 2 ^ (ell+1) := by
    have H := QuantumUniformSolver.excess_le_population (modularKey (q:=q) left right)
    rw [Fintype.card_prod, count_words, count_words, ← pow_add] at H
    exact hGuess.trans (by rw [pow_succ]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 H)
  have hpoint (t : RoundedSeeds left right dl dr) :
      (99 : ℝ) / 2000 * (if good t then 1 else 0) ≤ trial t := by
    by_cases ht : good t
    · simp only [ht, ite_true, mul_one]
      let v := beforeForward a b nl nr (readAt rl t) (readAt rr t) (ell+2)
      let w := cleanWorkspace (Fin (ell+1) × Addresses left right dl dr q) (ell+2) ell
      let source := forwardPrepared ell (3*(ell+2)) v
      let K := Fintype.card (Word right)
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
      have href := word_numeric_probability left right il ir hUV hQ hell B (by exact_mod_cast hB) _ hw source hp
        (by exact_mod_cast hGuess) (by exact_mod_cast hF) (forwardPrepared_to_ideal ell ell hQ v hn a b w he)
      have hSize : K ≤ 2^ell := by
        unfold K
        rw [count_words]
        exact Nat.pow_le_pow_right (by decide) (by unfold ell; omega)
      have H := rotatedNativeLaw_event left right B K hB Fintype.card_pos hQ hUV hSize hF hBhi
        source hp (collision a b) href
      simpa only [trial,coherentAnglePerSeed,source,v,K,rl,rr] using H
    · simp only [ht, ite_false, mul_zero]
      exact Finset.sum_nonneg fun r _ => by
        cases collision a b r <;> simp [(coherentAnglePerSeed left right dl dr hQ t B).weight_nonneg]
  have H := Q.expect_mono hpoint
  rw [Q.expect_mul_const] at H
  change (99 : ℝ) / 2000 * Q.mass good ≤ Q.expect trial at H
  unfold coherentAngleSampler
  rw [QRACMNativeTableSeed.tape_eq, bind_residue_event]
  exact (mul_le_mul_of_nonneg_left hgood (by norm_num : (0 : ℝ) ≤ 99/2000)).trans' (by norm_num) |>.trans H

variable (d : ℕ)

def coherentAngleAttempt (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) : Law (Option (Witness (left++right))) :=
  sampledRecovery (q:=q) left right d hd (coherentAngleSampler left right dl dr hl hr hq B)

theorem coherentAngleAttempt_sound (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hd : d ≤ left.length) (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) (xy : Witness (left++right))
    (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (coherentAngleAttempt (q:=q) left right dl dr d hl hr hd hq B).weight (some xy) = 0 :=
  sampledRecovery_sound (q:=q) left right d hd _ xy bad

theorem coherentAngleAttempt_success (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) (hB : 0 < B)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hGuess : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right))) :
    (29403 : ℝ) / 12800000 ≤ success (coherentAngleAttempt (q:=q) left right dl dr d hl hr hd hQ B) := by
  have h := coherentAngleSampler_success left right dl dr hl hr il ir hell hUV hQ B hB hF hGuess
  have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3 / 64)
  have hc := sampledRecovery_bound (q:=q) left right d hd (coherentAngleSampler left right dl dr hl hr hQ B)
  unfold coherentAngleAttempt
  nlinarith only [hs,hc]

end
end PESS.QRACMPrepared
