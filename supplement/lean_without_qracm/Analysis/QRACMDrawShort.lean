import Analysis.QRACMDrawPartner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace PESS.QRACMDraw

open scoped BigOperators
open QuantumAmplification SearchExecution DenseAlgorithmLaw

private theorem odd_square_sum (L : ℕ) :
    (∑ j ∈ Finset.range L, ((2 : ℝ) * j + 1) ^ 2) =
      (L : ℝ) * (4 * (L : ℝ) ^ 2 - 1) / 3 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- A uniform number of Grover rounds gives the quadratic short-run gain
until the amplitude is large enough for constant-probability search. -/
theorem randomized_success_short_lower (θ : ℝ) (L : ℕ) (hθ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 4)
    (hL : 0 < L) :
    min ((1 : ℝ) / 4) ((L : ℝ) ^ 2 * Real.sin θ ^ 2 / 4) ≤
      (∑ j ∈ Finset.range L, Real.sin (((2 : ℝ) * j + 1) * θ) ^ 2) / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_cases hlarge : Real.pi ≤ 4 * (L : ℝ) * θ
  · have hsine := Real.mul_le_sin (x := 2 * θ) (by positivity) (by linarith)
    have h := mul_le_mul_of_nonneg_left hsine hLr.le
    have hcap : 1 ≤ (L : ℝ) * Real.sin (2 * θ) := calc
      _ ≤ (4 * (L : ℝ) * θ) / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith)
      _ ≤ _ := by convert h using 1; ring
    exact (min_le_left _ _).trans (randomized_success_lower_bound θ L hL
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) hcap)
  · apply (min_le_right _ _).trans
    apply (le_div_iff₀ hLr).2
    have hπ : (1 : ℝ) / 2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).2
      (by linarith [Real.pi_lt_four])
    have hs0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
    have hpoint (j : ℕ) (hj : j ∈ Finset.range L) :
        ((2 : ℝ) * j + 1) ^ 2 * (Real.sin θ ^ 2 / 4) ≤
          Real.sin (((2 : ℝ) * j + 1) * θ) ^ 2 := by
      have hjr : ((j : ℝ) + 1) ≤ L := by
        exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ L)
      let x := ((2 : ℝ) * j + 1) * θ
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hx₁ : x ≤ Real.pi / 2 := by
        have hprod := mul_le_mul_of_nonneg_right
          (show (2 : ℝ) * j + 1 ≤ 2 * L by linarith) hθ.le
        push Not at hlarge
        dsimp [x]
        nlinarith only [hprod, hlarge]
      have hlinear : ((2 : ℝ) * j + 1) * Real.sin θ / 2 ≤ Real.sin x := calc
        _ ≤ x / 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) (by positivity)) (by norm_num)
        _ ≤ (2 / Real.pi) * x := by
          have hm := mul_le_mul_of_nonneg_right hπ hx0
          linarith only [hm]
        _ ≤ _ := Real.mul_le_sin hx0 hx₁
      have h₀ : 0 ≤ ((2 : ℝ) * j + 1) * Real.sin θ / 2 := by positivity
      have hsquare := pow_le_pow_left₀ h₀ hlinear 2
      dsimp [x] at hsquare
      convert hsquare using 1; ring
    have hone : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hjensen : (L : ℝ) ^ 3 ≤ ∑ j ∈ Finset.range L, ((2 : ℝ) * j + 1) ^ 2 := by
      rw [odd_square_sum]
      have hsq : 1 ≤ (L : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hone 2
      nlinarith [mul_nonneg hLr.le (sub_nonneg.mpr hsq)]
    calc
      _ = (L : ℝ) ^ 3 * (Real.sin θ ^ 2 / 4) := by ring
      _ ≤ (∑ j ∈ Finset.range L, ((2 : ℝ) * j + 1) ^ 2) * (Real.sin θ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hjensen (by positivity)
      _ = ∑ j ∈ Finset.range L, ((2 : ℝ) * j + 1) ^ 2 * (Real.sin θ ^ 2 / 4) := by
        rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum hpoint


/-- The measured search bound instantiated on the actual padded uniform
source, with its extra mark register included in the denominator. -/
theorem short_search_success {A : Type} [Fintype A] [Nonempty A] (p : A → Bool)
    (L : ℕ) (hL : 0 < L) (hp : ∃ a, p a = true) :
    min ((1 : ℝ) / 4) ((L : ℝ) ^ 2 * markedCount p / (16 * searchDimension A)) ≤
      success (searchLaw p L) := by
  let src : State (SearchBasis A) := uniformSource
  let mark := searchMark p
  let θ := sourceAngle src mark
  have hmpos : 0 < markedMass mark src :=
    (by positivity : 0 < 1 / (64 * (Fintype.card A : ℝ))).trans_le (uniform_marked_lower p hp)
  have hmlep := uniform_marked_le_quarter p
  have hmlt : markedMass mark src < 1 := hmlep.trans_lt (by norm_num)
  have hθ : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hmpos)
  have hθ₁ : θ ≤ Real.pi / 4 := calc
    _ ≤ Real.pi / 6 := by
      change Real.arcsin (Real.sqrt (markedMass mark src)) ≤ _
      apply (Real.arcsin_le_iff_le_sin _ _).mpr
      · rw [Real.sin_pi_div_six]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num; exact hmlep)
      · exact ⟨by linarith [Real.sqrt_nonneg (markedMass mark src)],
          Real.sqrt_le_one.mpr hmlt.le⟩
      · constructor <;> linarith [Real.pi_pos]
    _ ≤ _ := by linarith [Real.pi_pos]
  have hs : Real.sin θ ^ 2 = (markedCount p : ℝ) / (4 * searchDimension A) := by
    change Real.sin (sourceAngle src mark) ^ 2 = _
    rw [sin_sourceAngle _ _ hmlt.le, Real.sq_sqrt hmpos.le]
    exact uniform_markedMass p
  have h := randomized_success_short_lower θ L hθ hθ₁ hL
  let s := sourceSplit src mark uniformSource_mass hmpos hmlt
  have hsrc : s.stateAt θ = src := sourceSplit_stateAt src mark uniformSource_mass hmpos hmlt
  have hrandom : randomizedSuccess src mark L =
      (∑ j ∈ Finset.range L, Real.sin (((2 : ℝ) * j + 1) * θ) ^ 2) / L := by
    rw [← hsrc]
    unfold randomizedSuccess
    simp_rw [s.run_markedMass]
  rw [DenseAlgorithmLaw.search_success, cappedOutputWeight_sum]
  change _ ≤ randomizedSuccess src mark L
  rw [hrandom]
  rw [hs] at h
  have hscale : (L : ℝ) ^ 2 * ((markedCount p : ℝ) / (4 * searchDimension A)) / 4 =
      (L : ℝ) ^ 2 * markedCount p / (16 * searchDimension A) := by
    ring
  rwa [hscale] at h

/-- Each marked address receives the total success probability divided by
the number of marked addresses. -/
theorem short_search_weight_lower {A : Type} [Fintype A] [Nonempty A] (p : A → Bool)
    (L : ℕ) (hL : 0 < L) (a : A) (ha : p a = true) :
    min (1 / (4 * (markedCount p : ℝ))) ((L : ℝ) ^ 2 / (16 * searchDimension A)) ≤
      (searchLaw p L).weight (some a) := by
  let w := (searchLaw p L).weight (some a)
  have hweights (b : A) : (searchLaw p L).weight (some b) =
      if p b = true then w else 0 := by
    by_cases hb : p b = true
    · simpa only [hb, ite_true] using marked_weights_equal p L hb ha
    · have hbf := Bool.eq_false_iff.mpr hb
      rw [ite_eq_right hb]
      exact cappedOutputWeight_invalid p L b hbf
  have hsuccess : success (searchLaw p L) = (markedCount p : ℝ) * w := by
    unfold success
    simp_rw [hweights]
    rw [← Finset.sum_filter]
    simp [markedCount]
  have hU : (0 : ℝ) < markedCount p := by exact_mod_cast markedCount_pos p ⟨a, ha⟩
  have h := short_search_success p L hL ⟨a, ha⟩
  rw [hsuccess] at h
  change _ ≤ w
  apply (mul_le_mul_iff_right₀ hU).mp
  rw [mul_min_of_nonneg _ _ hU.le]
  have hl : (markedCount p : ℝ) * (1 / (4 * (markedCount p : ℝ))) = 1 / 4 := by
    field_simp [hU.ne']
  have hr : (markedCount p : ℝ) * ((L : ℝ) ^ 2 / (16 * searchDimension A)) =
      (L : ℝ) ^ 2 * markedCount p / (16 * searchDimension A) := by ring
  rw [hl, hr]
  exact h


/-- The factor two counts the literal maximum number of rounds. -/
def shortDrawCap (R : ℕ) : ℕ :=
  2 * (Nat.sqrt R + 1)

theorem shortDrawCap_le (R : ℕ) : (shortDrawCap R : ℝ) ≤ 2 * Real.sqrt R + 2 := by
  have h := (PESS.QuantumExcessExecution.nat_sqrt_bounds R).1
  unfold shortDrawCap
  push_cast
  linarith

/-- At the manuscript's address and mark-count bounds, each successful draw
address has at least the weight needed by the partner search. -/
theorem short_search_bin_weight {A : Type} [Fintype A] [Nonempty A] (p : A → Bool)
    (a : A) (ha : p a = true) (P M K R : ℕ) (hP : 0 < P) (hM : 0 < M) (hK : 0 < K)
    (hB : (Fintype.card A : ℝ) ≤ P * R * M / K)
    (hU : (markedCount p : ℝ) ≤ 2 * P ^ 2 * M / K) :
    (K : ℝ) / (8 * P ^ 2 * M) ≤ (searchLaw p (shortDrawCap R)).weight (some a) := by
  let L := shortDrawCap R
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmarks : (0 : ℝ) < markedCount p := by exact_mod_cast markedCount_pos p ⟨a, ha⟩
  have hdom : (0 : ℝ) < searchDimension A := by
    exact_mod_cast QuantumPaddedExecution.sourceDimension_pos (Fintype.card A)
  apply le_trans _ (short_search_weight_lower p L (by dsimp [L, shortDrawCap]; positivity) a ha)
  apply le_min
  · have hb := (le_div_iff₀ hKr).mp hU
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hb]
  · have hD : (searchDimension A : ℝ) ≤ 2 * (Fintype.card A : ℝ) := by
      exact_mod_cast (searchDimension_bounds (X := A)).2.le
    have hBK := (le_div_iff₀ hKr).mp hB
    have hDK := mul_le_mul_of_nonneg_right hD hKr.le
    have hLsq : 4 * (R : ℝ) ≤ (L : ℝ) ^ 2 := by
      have hR : (R : ℝ) ≤ ((Nat.sqrt R : ℝ) + 1) ^ 2 := by
        exact_mod_cast (Nat.lt_succ_sqrt' R).le
      dsimp [L, shortDrawCap]
      push_cast
      nlinarith only [hR]
    have hPP : (P : ℝ) ≤ (P : ℝ) ^ 2 :=
      by nlinarith [mul_nonneg (show (0 : ℝ) ≤ P by positivity) (sub_nonneg.mpr hPr)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ 32 * (P : ℝ) * R * M := by nlinarith only [hBK, hDK]
      _ ≤ (L : ℝ) ^ 2 * (8 * P * M) := by
        have h := mul_le_mul_of_nonneg_right hLsq (show (0 : ℝ) ≤ 8 * P * M by positivity)
        nlinarith only [h]
      _ ≤ _ := by gcongr


/-- The probability bound for the complete draw and partner attempt in a
good residue bin, with the short-search weights derived from the actual
amplification circuit. -/
theorem partnerAttempt_success_in_bin
    {X A : Type} [Fintype X] [Fintype A] [LinearOrder X] [DecidableEq A] [Nonempty A]
    (key : X → ℤ) (read : A → Option X) (witnesses : Finset (Option A)) (mate : Option A → A)
    (hfix : FixedPartners key read witnesses mate) (T M P K Δ R : ℕ)
    (hP : 0 < P) (hM : 0 < M) (hK : 0 < K) (hT : T * K ≤ M)
    (hsize : (Δ : ℝ) / (64 * K) ≤ witnesses.card)
    (hscale : 4096 * P ^ 2 * M ≤ T * Δ)
    (hB : (Fintype.card A : ℝ) ≤ P * R * M / K)
    (hU : (markedCount (fun a => (read a).isSome) : ℝ) ≤ 2 * P ^ 2 * M / K) :
    (5 : ℝ) / 36 ≤ success (partnerAttempt key read T (shortDrawCap R) M P Δ) := by
  have hscale0 : 0 < T * Δ := lt_of_lt_of_le (by positivity) hscale
  have hΔ : 0 < Δ := Nat.pos_of_ne_zero (fun h => by simp [h] at hscale0)
  have hc : 0 < witnesses.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (Δ : ℝ) / (64 * K)) hsize)
  obtain ⟨o, ho⟩ := Finset.card_pos.mp hc
  obtain ⟨x, y, hx, hy, hne, hkey⟩ := hfix.2 o ho
  cases o with
  | none => simp at hx
  | some a =>
    have ha : (read a).isSome = true := by simp [show read a = some x from hx]
    exact partnerAttempt_success_of_weight key read witnesses mate hfix T (shortDrawCap R)
      M P K Δ hP hM hK hT hsize hscale a ha
      (short_search_bin_weight (fun a => (read a).isSome) a ha P M K R hP hM hK hB hU)

end PESS.QRACMDraw
