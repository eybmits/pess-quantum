import Analysis.QRACMPreparedNumeric
import Analysis.QRACMPreparedRecovery

/-!
# Original half masks and compiled factor inputs

The table decoder labels a subset by its Boolean list. The compiled Fourier
product uses the corresponding binary digit box. The two representations
have the same integer sum and Fourier spectrum.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open PivotAccess ModularBranchLaw PaperSimpleSampler PaperWindowHalves

noncomputable section

def binaryWord (ws : List ℕ) (x : BinaryBox ws) : Word ws :=
  ⟨boxBits x, by simp [boxBits]⟩

private theorem binaryWord_injective (ws : List ℕ) : Function.Injective (binaryWord ws) := by
  intro x y he
  apply split_injective [] ws
  simpa only [splitBox, List.length_nil, List.take_zero, List.drop_zero, Prod.mk.injEq, true_and,
    binaryWord] using congrArg Subtype.val he

def binaryWordEquiv (ws : List ℕ) : BinaryBox ws ≃ Word ws :=
  Equiv.ofBijective (binaryWord ws) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨binaryWord_injective ws, by simp [BinaryBox, WindowCappedTables.count_words]⟩)

theorem binaryWord_key (ws : List ℕ) (q : ℕ) [NeZero q] (x : BinaryBox ws) :
    WindowCappedPivot.key ws q (binaryWordEquiv ws x) =
      ExcessFourier.boxSum (fun _ : Fin ws.length => 2) (residueWeights ws) x := by
  have H := box_key [] ws q x
  simpa [WindowCappedPivot.key, binaryWordEquiv, binaryWord, natKey, splitBox,
    PESSProof.Integer.selectedSum] using H

theorem word_fourier (ws : List ℕ) (q : ℕ) [NeZero q] (k : ZMod q) :
    W (WindowCappedPivot.key ws q) k =
      W (ExcessFourier.boxSum (fun _ : Fin ws.length => 2) (residueWeights ws)) k := by
  simp only [W, ExcessFourier.fourierPlus_profile]
  have H := (binaryWordEquiv ws).sum_comp (fun y : Word ws =>
    ZMod.stdAddChar (WindowCappedPivot.key ws q y * k))
  simp_rw [binaryWord_key] at H
  exact H.symm

def wordDigits {q : ℕ} [NeZero q] (p : ℕ) (ws : List ℕ) (k : ZMod q) :
    PaperWindowCompare.Pair :=
  PaperWindowFactors.digits p (fun _ : Fin ws.length => 2) (residueWeights ws) k

/-- The factor precision holds on the actual Boolean-list half keys. -/
theorem wordDigits_accurate (left right : List ℕ) (q : ℕ) [NeZero q] (p : ℕ) :
    PaperWindowCompare.Accurate (WindowCappedPivot.key left q) (WindowCappedPivot.key right q)
      (wordDigits p left) (wordDigits p right) (PaperWindowFactors.bits p) ((1/2 : ℝ)^p) := by
  intro k hk
  unfold wordDigits
  rw [word_fourier left q k, word_fourier right q k]
  exact PaperWindowFactors.two_halves p (fun _ : Fin left.length => 2)
    (fun _ : Fin right.length => 2) (residueWeights left) (residueWeights right) k hk

def factorPrecision (ell : ℕ) : ℕ := 3 * (ell+1)

/-- Instantiate the rounded-factor sampler directly on the original words
used by the compressed decoder. -/
theorem word_numeric_probability {q : ℕ} [NeZero q] {W : Type} [Fintype W]
    (left right : List ℕ)
    (ha : Function.Injective (WindowCappedPivot.key left q))
    (hb : Function.Injective (WindowCappedPivot.key right q))
    (hUV : left.length ≤ right.length) (hQ : q ≤ 2 ^ (left.length+right.length))
    (hell : 4 ≤ left.length+right.length) (B : ℝ) (hB : 1 ≤ B)
    (w : QuantumAmplification.State W) (hw : QuantumAmplification.mass w = 1)
    (v : QuantumAmplification.State (Half q × W)) (hv : QuantumAmplification.mass v = 1) :
    let a := WindowCappedPivot.key left q
    let b := WindowCappedPivot.key right q
    let ell := left.length+right.length
    let p := factorPrecision ell
    let l := wordDigits p left
    let r := wordDigits p right
    B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) →
    (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)) : ℝ) ≤ B →
    QuantumAmplification.mass (v - idealInput a b w) ≤ (1/64 : ℝ) ^ (ell+1) →
    (1 : ℝ) / 10 ≤
      averagedEvent (numericOutput a b l r (PaperWindowFactors.bits p) B v) flag
        (residueEvent (collision a b)) (preparedCap (Fintype.card (Word right))) := by
  intro a b ell p l r hi lo herr
  let ε := (1/2 : ℝ) ^ p
  have hε : ε = (1/8 : ℝ) ^ (ell+1) := by
    dsimp only [ε, p, factorPrecision]
    rw [pow_mul]
    norm_num
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1/8 := by
    rw [hε]
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1/8 : ℝ) ≤ 1) (show 1 ≤ ell+1 by omega)
  have hp : ε ^ 2 / (32 * B) ≤ (1/64 : ℝ) ^ (ell+1) := by
    have hεsq : ε ^ 2 = (1/64 : ℝ) ^ (ell+1) := by
      rw [hε, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [← hεsq]
    exact div_le_self (sq_nonneg _) (by linarith)
  have hs : 3 * ε ≤ Real.sqrt (2*B) := by
    have h := Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ 2*B)
    linarith
  have hm := WindowCappedTables.count_words left
  have hn := WindowCappedTables.count_words right
  have hsize : Fintype.card (Word right) ≤ 2 ^ ell := by
    rw [hn]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [ell]; omega)
  exact numerical_prepared_probability a b l r (PaperWindowFactors.bits p) B ε w hw v hv ha hb
    ell hell hsize herr (by rw [hm, hn, ← pow_add]; exact hQ)
    (by rw [hm,hn]; exact Nat.pow_le_pow_right (by decide) hUV) (by linarith) lo hi
    hε₀ (wordDigits_accurate left right q p) hs hp

/-- A common padded register really contains the bits of a decoder's word. -/
def wordName {ws : List ℕ} (width : ℕ) (w : Word ws) : BitVec width :=
  BitVec.ofNat width (PaddedDense.code w.val)

theorem wordName_injective (ws : List ℕ) (width : ℕ) (hwidth : ws.length ≤ width) :
    Function.Injective (wordName (ws := ws) width) := by
  intro x y h
  have bound (z : Word ws) : PaddedDense.code z.val < 2 ^ width := by
    exact (PaddedDense.code_lt z.val).trans_le
      (Nat.pow_le_pow_right (by decide) (z.property.le.trans hwidth))
  have he := congrArg BitVec.toNat h
  simp only [wordName, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound x), Nat.mod_eq_of_lt (bound y)] at he
  apply Subtype.ext
  have hd := PaddedDense.digits_code x.val
  have hy := PaddedDense.digits_code y.val
  rw [x.property, he] at hd
  rw [y.property] at hy
  exact hd.symm.trans hy

end
end PESS.QRACMPrepared
