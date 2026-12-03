module

public import PESS.QuantumFourierMeasurement
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Finite phase-estimation rounding bounds

The decoder is natural integer arithmetic. A conservative geometric-series
estimate bounds the total wrong-residue mass by q²/M. Choosing a binary time
register with M at least a fixed multiple of q² therefore suffices for the
measured Fourier primitive while using only logarithmically many wires.
-/

namespace PESS.QuantumPhaseBounds

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumFourierMeasurement

variable {q M : ℕ} [NeZero q] [NeZero M]

/-- Nearest integer, with halves rounded upward, computed by integer division. -/
def roundedIndex (y : ZMod M) : ℕ := (2 * q * y.val + M) / (2 * M)

def decode (y : ZMod M) : ZMod q := (roundedIndex (q := q) y : ℕ)

omit [NeZero q] in
theorem roundedIndex_round (y : ZMod M) :
    (roundedIndex (q := q) y : ℤ) = round ((q : ℝ) * y.val / M) := by
  rw [round_eq]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have he : (q : ℝ) * y.val / M + 1 / 2 =
      ((2 * q * y.val + M : ℕ) : ℝ) / (2 * M : ℕ) := by
    push_cast
    field_simp
  rw [he, Int.floor_div_natCast, Int.floor_natCast]
  norm_cast

theorem round_eq_of_distance_lt (x : ℝ) (z : ℤ) (h : |x - z| < 1 / 2) :
    round x = z := by
  apply round_eq_iff.mpr
  have hs := abs_lt.mp h
  constructor <;> linarith

/-- A wrong residue is separated from every integer translate of its phase. -/
theorem wrong_residue_distance (r : ZMod q) (y : ZMod M) (hwrong : decode y ≠ r) (z : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |((r.val : ℝ) / q - (y.val : ℝ) / M) - z| := by
  by_contra hbad
  have hbad' := lt_of_not_ge hbad
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let k : ℤ := (r.val : ℤ) - (q : ℤ) * z
  have hdist : |(q : ℝ) * y.val / M - k| < 1 / 2 := by
    have he : (q : ℝ) * y.val / M - k =
        -(q * (((r.val : ℝ) / q - (y.val : ℝ) / M) - z)) := by
      dsimp [k]
      push_cast
      field_simp
      ring
    rw [he, abs_neg, abs_mul, abs_of_pos hq]
    have hm := mul_lt_mul_of_pos_left hbad' hq
    have hcancel : (q : ℝ) * (1 / (2 * q)) = 1 / 2 := by field_simp
    rwa [hcancel] at hm
  have hround := round_eq_of_distance_lt _ k hdist
  apply hwrong
  unfold decode
  have hcast : ((roundedIndex (q := q) y : ℕ) : ZMod q) = (k : ZMod q) := by
    have hz := congrArg (fun z : ℤ => (z : ZMod q))
      ((roundedIndex_round (q := q) y).trans hround)
    simpa using hz
  rw [hcast]
  simp [k]

/-- Elementary chord lower bound using the nearest integer phase representative. -/
theorem phase_chord_lower (theta : ℝ) :
    4 * |theta - round theta| ≤
      ‖Complex.exp (Complex.I * ((2 * Real.pi * theta : ℝ) : ℂ)) - 1‖ := by
  let delta : ℝ := theta - round theta
  have hd : |delta| ≤ 1 / 2 := abs_sub_round theta
  have hangle : |Real.pi * delta| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |delta| ≤ |Real.sin (Real.pi * delta)| := by
    calc
      _ = (2 / Real.pi) * |Real.pi * delta| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp
      _ ≤ _ := Real.mul_abs_le_abs_sin hangle
  have hperiod : |Real.sin (Real.pi * delta)| = |Real.sin (Real.pi * theta)| := by
    have he : Real.pi * delta = Real.pi * theta - (round theta : ℝ) * Real.pi := by
      dsimp [delta]
      ring
    rw [he, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  rw [hperiod] at hsin
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have he : (2 * Real.pi * theta) / 2 = Real.pi * theta := by ring
  rw [he, Real.norm_eq_abs, abs_mul]
  norm_num
  change 4 * |delta| ≤ _
  linarith

noncomputable def phaseGap (r : ZMod q) (y : ZMod M) : ℝ :=
  (r.val : ℝ) / q - (y.val : ℝ) / M

theorem wrong_residue_chord (r : ZMod q) (y : ZMod M) (hwrong : decode y ≠ r) :
    2 / (q : ℝ) ≤
      ‖Complex.exp (Complex.I * ((2 * Real.pi * phaseGap r y : ℝ) : ℂ)) - 1‖ := by
  have hd := wrong_residue_distance r y hwrong (round (phaseGap r y))
  have hc := phase_chord_lower (phaseGap r y)
  change 1 / (2 * (q : ℝ)) ≤ |phaseGap r y - round (phaseGap r y)| at hd
  have he : (2 : ℝ) / q = 4 * (1 / (2 * (q : ℝ))) := by ring
  rw [he]
  linarith


noncomputable def phaseRatio (r : ZMod q) (y : ZMod M) : ℂ :=
  ZMod.stdAddChar r * ZMod.stdAddChar (-y)

theorem phaseRatio_exp (r : ZMod q) (y : ZMod M) :
    phaseRatio r y = Complex.exp (Complex.I * ((2 * Real.pi * phaseGap r y : ℝ) : ℂ)) := by
  have hr : ZMod.stdAddChar r =
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / q) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hy : ZMod.stdAddChar (-y) =
      Complex.exp (2 * Real.pi * Complex.I * (-(y.val : ℂ)) / M) := by
    have h := ZMod.stdAddChar_coe (N := M) (-(y.val : ℤ))
    simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using h
  rw [phaseRatio, hr, hy, ← Complex.exp_add]
  congr 1
  simp only [phaseGap, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

theorem phaseRatio_norm (r : ZMod q) (y : ZMod M) : ‖phaseRatio r y‖ = 1 := by
  simp [phaseRatio, ZMod.stdAddChar_apply]

theorem sum_zmod_values (f : ℕ → ℂ) :
    (∑ t : ZMod M, f t.val) = ∑ t ∈ Finset.range M, f t := by
  cases M with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact Fin.sum_univ_eq_sum_range f (m + 1)

/-- The exact phase kernel is the finite geometric sum of the phase ratio. -/
theorem phaseKernel_geometric (r : ZMod q) (y : ZMod M) :
    phaseKernel r y = (∑ t ∈ Finset.range M, (phaseRatio r y) ^ t) / (M : ℂ) := by
  rw [phaseKernel_sum]
  have hterm (t : ZMod M) :
      ZMod.stdAddChar (-(t * y)) * ZMod.stdAddChar ((t.val : ZMod q) * r) =
        (phaseRatio r y) ^ t.val := by
    have hleft : -(t * y) = t.val • (-y) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      ring
    have hright : (t.val : ZMod q) * r = t.val • r := by rw [nsmul_eq_mul]
    rw [hleft, hright, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
    simp only [phaseRatio, mul_pow]
    ring
  have hsum :
      (∑ t : ZMod M, ZMod.stdAddChar (-(t * y)) / (M : ℂ) *
        ZMod.stdAddChar ((t.val : ZMod q) * r)) =
      (∑ t : ZMod M, (phaseRatio r y) ^ t.val) / (M : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← hterm]
    ring
  rw [hsum, sum_zmod_values]

/-- A deliberately conservative pointwise estimate suffices for logarithmic wires. -/
theorem wrong_kernel_norm (r : ZMod q) (y : ZMod M) (hwrong : decode y ≠ r) :
    ‖phaseKernel r y‖ ≤ (q : ℝ) / M := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hgap : 2 / (q : ℝ) ≤ ‖phaseRatio r y - 1‖ := by
    rw [phaseRatio_exp]
    exact wrong_residue_chord r y hwrong
  let S : ℂ := ∑ t ∈ Finset.range M, (phaseRatio r y) ^ t
  have hg : S * (phaseRatio r y - 1) = (phaseRatio r y) ^ M - 1 :=
    geom_sum_mul _ _
  have hn : ‖S‖ * ‖phaseRatio r y - 1‖ ≤ 2 := by
    rw [← norm_mul, hg]
    calc
      _ ≤ ‖(phaseRatio r y) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, phaseRatio_norm]; norm_num
  have hs : ‖S‖ ≤ q := by
    have hm := mul_le_mul_of_nonneg_left hgap (norm_nonneg S)
    have hprod : ‖S‖ * (2 / (q : ℝ)) ≤ 2 := hm.trans hn
    have hc := mul_le_mul_of_nonneg_right hprod hq.le
    field_simp at hc
    nlinarith
  rw [phaseKernel_geometric, norm_div]
  change ‖S‖ / ‖(M : ℂ)‖ ≤ _
  have hnorm : ‖(M : ℂ)‖ = (M : ℝ) := by simp
  rw [hnorm]
  exact div_le_div_of_nonneg_right hs hM.le

/-- Uniform wrong-residue probability, derived from the actual kernel. -/
theorem wrong_kernel_mass (r : ZMod q) :
    (∑ y : ZMod M, if decode y ≠ r then Complex.normSq (phaseKernel r y) else 0) ≤
      (q : ℝ) ^ 2 / M := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hb (y : ZMod M) :
      (if decode y ≠ r then Complex.normSq (phaseKernel r y) else 0) ≤ ((q : ℝ) / M) ^ 2 := by
    split_ifs with hy
    · rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (wrong_kernel_norm r y hy) 2
    · positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hb y)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have he : (M : ℝ) * ((q : ℝ) / M) ^ 2 = (q : ℝ) ^ 2 / M := by field_simp
  rwa [he] at hsum


noncomputable def decodedWeight (v : State (ZMod q)) (r : ZMod q) : ℝ :=
  ∑ y : ZMod M, if decode y = r then mass (phaseOutput v y) else 0

theorem decodedWeight_nonneg (v : State (ZMod q)) (r : ZMod q) :
    0 ≤ decodedWeight (M := M) v r := by
  apply Finset.sum_nonneg
  intro y hy
  split
  · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  · rfl

theorem decodedWeight_sum (v : State (ZMod q)) :
    (∑ r : ZMod q, decodedWeight (M := M) v r) = mass v := by
  unfold decodedWeight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact phaseOutput_total v

theorem bool_sum {Y : Type*} [Fintype Y] (b : Bool) (f : Y → ℝ) :
    (if b then ∑ y, f y else 0) = ∑ y, if b then f y else 0 := by
  cases b <;> simp

noncomputable def decodedEvent (mark : ZMod q → Bool) (v : State (ZMod q)) : ℝ :=
  ∑ r : ZMod q, if mark r then decodedWeight (M := M) v r else 0

theorem decodedEvent_mixture (mark : ZMod q → Bool) (v : State (ZMod q)) :
    decodedEvent (M := M) mark v =
      ∑ r : ZMod q, Complex.normSq (inverseQFT v r) *
        ∑ y : ZMod M, if mark (decode y) then Complex.normSq (phaseKernel r y) else 0 := by
  have he : decodedEvent (M := M) mark v =
      ∑ y : ZMod M, if mark (decode y) then mass (phaseOutput v y) else 0 := by
    unfold decodedEvent decodedWeight
    simp_rw [bool_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_eq_single (decode y)]
    · simp
    · intro r hr hne
      simp [Ne.symm hne]
    · simp
  rw [he]
  simp_rw [phaseOutput_mixture, bool_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  cases mark (decode y) <;> simp

theorem correct_kernel_mass (r : ZMod q) :
    1 - (q : ℝ) ^ 2 / M ≤
      ∑ y : ZMod M, if decode y = r then Complex.normSq (phaseKernel r y) else 0 := by
  have he :
      (∑ y : ZMod M, if decode y = r then Complex.normSq (phaseKernel r y) else 0) +
      (∑ y : ZMod M, if decode y ≠ r then Complex.normSq (phaseKernel r y) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have ht (y : ZMod M) :
        (if decode y = r then Complex.normSq (phaseKernel r y) else 0) +
        (if decode y ≠ r then Complex.normSq (phaseKernel r y) else 0) = Complex.normSq (phaseKernel r y) := by
      by_cases h : decode y = r <;> simp [h]
    simp_rw [ht]
    exact phaseKernel_normalized r
  linarith [wrong_kernel_mass (M := M) r]

/-- Relative event retention: correctly decoded Fourier labels preserve every event. -/
theorem decodedEvent_lower (mark : ZMod q → Bool) (v : State (ZMod q)) :
    (1 - (q : ℝ) ^ 2 / M) * markedMass mark (inverseQFT v) ≤
      decodedEvent (M := M) mark v := by
  rw [decodedEvent_mixture]
  unfold markedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  cases hm : mark r with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    apply mul_nonneg (Complex.normSq_nonneg _)
    exact Finset.sum_nonneg (fun y _ => by split <;> first | exact Complex.normSq_nonneg _ | positivity)
  | true =>
    simp only [↓reduceIte]
    have hi : (∑ y : ZMod M, if decode y = r then Complex.normSq (phaseKernel r y) else 0) ≤
        ∑ y : ZMod M, if mark (decode y) then Complex.normSq (phaseKernel r y) else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : decode y = r
      · simp [h, hm]
      · simp only [h, ↓reduceIte]
        split <;> first | exact Complex.normSq_nonneg _ | positivity
    have h := (correct_kernel_mass (M := M) r).trans hi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg (inverseQFT v r))

/-- A binary time register of at least 2q² retains at least half of every Fourier event. -/
theorem decodedEvent_half (mark : ZMod q → Bool) (v : State (ZMod q))
    (hM : 2 * q ^ 2 ≤ M) :
    markedMass mark (inverseQFT v) / 2 ≤ decodedEvent (M := M) mark v := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hdelta : (q : ℝ) ^ 2 / M ≤ 1 / 2 := by
    apply (div_le_iff₀ hMr).2
    have h : 2 * (q : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
    linarith
  have h := decodedEvent_lower (M := M) mark v
  have hn := markedMass_nonneg mark (inverseQFT v)
  nlinarith

end PESS.QuantumPhaseBounds
