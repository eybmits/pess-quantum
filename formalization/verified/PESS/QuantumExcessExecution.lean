module

public import PESS.QuantumAmplification
public import PESS.IdealSampler
public import PESS.FourierBounds
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Exact execution of the Fourier excess sampler

This module constructs an explicit normalized flag-loading state, executes
the recursive reflection/oracle program, and applies the normalized inverse
Fourier transform to the flag-one component. The collision event is an
actual Born mass of that executed state, not an assumed distribution.

The source register here has exact dimension `q`. This is ideal finite-
dimensional semantics. Synthesizing its preparation and arbitrary-modulus
QFT with finite gates, precision, and costs remains a separate obligation.
-/

namespace PESS.QuantumExcessExecution

open scoped BigOperators
open QuantumAmplification

variable {q : ℕ} [NeZero q]

def flag (x : ZMod q × Bool) : Bool := x.2

/-- A flag-loading source with a uniform q-dimensional index register. -/
noncomputable def loadSource (a : ZMod q → ℂ) : State (ZMod q × Bool) :=
  fun x => if x.2 then a x.1 / (Real.sqrt q : ℂ)
    else (Real.sqrt (1 - Complex.normSq (a x.1)) : ℂ) / (Real.sqrt q : ℂ)

omit [NeZero q] in
theorem sqrt_q_normSq : Complex.normSq (Real.sqrt q : ℂ) = q := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg q)]

theorem loadSource_mass (a : ZMod q → ℂ)
    (ha : ∀ k, Complex.normSq (a k) ≤ 1) : mass (loadSource a) = 1 := by
  unfold mass loadSource
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Complex.normSq_div]
  simp only [sqrt_q_normSq]
  simp only [Complex.normSq_ofReal]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hterm (k : ZMod q) :
      Complex.normSq (a k) / (q : ℝ) +
        Real.sqrt (1 - Complex.normSq (a k)) * Real.sqrt (1 - Complex.normSq (a k)) /
          (q : ℝ) = 1 / (q : ℝ) := by
    rw [Real.mul_self_sqrt (sub_nonneg.mpr (ha k))]
    ring
  simp_rw [hterm]
  simp [ZMod.card, hq]

theorem loadSource_flag_mass (a : ZMod q → ℂ) :
    markedMass flag (loadSource a) = (∑ k, Complex.normSq (a k)) / q := by
  unfold markedMass flag loadSource
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero,
    Complex.normSq_div, sqrt_q_normSq]
  rw [Finset.sum_div]

theorem loadSource_flag_le_quarter (a : ZMod q → ℂ)
    (ha : ∀ k, Complex.normSq (a k) ≤ 1 / 4) :
    markedMass flag (loadSource a) ≤ 1 / 4 := by
  rw [loadSource_flag_mass]
  have hq : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  apply (div_le_iff₀ hq).2
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => ha k)
  simpa [ZMod.card, mul_comm] using h

/-- The normalized inverse QFT, with the manuscript's sign convention. -/
noncomputable def inverseQFT (v : ZMod q → ℂ) : ZMod q → ℂ :=
  fun r => ZMod.dft v r / (Real.sqrt q : ℂ)

theorem inverseQFT_smul (c : ℂ) (v : ZMod q → ℂ) :
    inverseQFT (c • v) = c • inverseQFT v := by
  unfold inverseQFT
  rw [map_smul]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem dft_mass (v : ZMod q → ℂ) :
    (∑ k, Complex.normSq (ZMod.dft v k)) = q * ∑ k, Complex.normSq (v k) := by
  have h := ExcessFourier.fourierPlus_parseval v
  have hperm : (∑ k, Complex.normSq (ZMod.dft v k)) =
      ∑ k, Complex.normSq (ExcessFourier.fourierPlus v k) := by
    apply Fintype.sum_equiv (Equiv.neg (ZMod q))
    intro k
    simp [ExcessFourier.fourierPlus]
  rw [hperm, h]

/-- The Fourier operation preserves actual total Born mass. -/
theorem inverseQFT_mass (v : ZMod q → ℂ) :
    mass (inverseQFT v) = mass v := by
  unfold mass inverseQFT
  simp_rw [Complex.normSq_div, sqrt_q_normSq]
  rw [← Finset.sum_div, dft_mass]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

theorem inverseQFT_fourierPlus (v : ZMod q → ℂ) :
    inverseQFT (ExcessFourier.fourierPlus v) =
      (Real.sqrt q : ℂ) • v := by
  unfold inverseQFT
  rw [ExcessFourier.dft_fourierPlus]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  have hq : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (NeZero.pos q) : (0 : ℝ) < q))
  have hs : (Real.sqrt q : ℂ) ^ 2 = q := by
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg q))
  field_simp
  linear_combination -(v r) * hs

/-- Exact source amplitudes: the Fourier excess coefficients divided by `4B`. -/
noncomputable def fourierAmplitudes (E : ZMod q → ℂ) (B : ℝ) : ZMod q → ℂ :=
  fun k => ExcessFourier.fourierPlus E k / (4 * B : ℂ)

noncomputable def excessSource (E : ZMod q → ℂ) (B : ℝ) : State (ZMod q × Bool) :=
  loadSource (fourierAmplitudes E B)

theorem excessSource_flag_mass (E : ZMod q → ℂ) (B : ℝ) (hB : B ≠ 0) :
    markedMass flag (excessSource E B) = (∑ r, Complex.normSq (E r)) / (16 * B ^ 2) := by
  rw [excessSource, loadSource_flag_mass]
  simp only [fourierAmplitudes, Complex.normSq_div]
  rw [← Finset.sum_div, ExcessFourier.fourierPlus_parseval]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hden : Complex.normSq (4 * B : ℂ) = 16 * B ^ 2 := by
    norm_num [Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  rw [hden]
  field_simp

/-- Inverting the actual loaded flag component gives the unnormalized excess. -/
theorem inverseQFT_loaded_flag (E : ZMod q → ℂ) (B : ℝ) :
    inverseQFT (fun k => excessSource E B (k, true)) = fun r => E r / (4 * B : ℂ) := by
  have hsource : (fun k => excessSource E B (k, true)) =
      ((4 * B : ℂ) * (Real.sqrt q : ℂ))⁻¹ • ExcessFourier.fourierPlus E := by
    funext k
    simp only [excessSource, loadSource, fourierAmplitudes, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsource, inverseQFT_smul, inverseQFT_fourierPlus]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  have hq : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (NeZero.pos q) : (0 : ℝ) < q))
  calc
    _ = (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)⁻¹ * (E r / (4 * B : ℂ)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hq, one_mul]

/-- A total radial clipping operation, including at zero and incorrect guesses. -/
noncomputable def clip (z : ℂ) : ℂ :=
  if Complex.normSq z ≤ 1 / 4 then z
  else z / (2 * Real.sqrt (Complex.normSq z) : ℂ)

theorem clip_eq (z : ℂ) (hz : Complex.normSq z ≤ 1 / 4) : clip z = z := by
  simp only [clip, hz, ↓reduceIte]

theorem clip_normSq (z : ℂ) : Complex.normSq (clip z) ≤ 1 / 4 := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hz : 0 < Complex.normSq z := by linarith
    have hd : Complex.normSq (2 * Real.sqrt (Complex.normSq z) : ℂ) =
        4 * Complex.normSq z := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt hz.le]
      norm_num
    rw [Complex.normSq_div, hd]
    apply (div_le_iff₀ (by positivity : 0 < 4 * Complex.normSq z)).2
    linarith

/-- The actual total source preparation: valid for every parameter guess. -/
noncomputable def clippedSource (E : ZMod q → ℂ) (B : ℝ) : State (ZMod q × Bool) :=
  loadSource (fun k => clip (fourierAmplitudes E B k))

theorem clippedSource_mass (E : ZMod q → ℂ) (B : ℝ) :
    mass (clippedSource E B) = 1 := by
  apply loadSource_mass
  intro k
  exact (clip_normSq _).trans (by norm_num)

theorem clippedSource_flag_le_quarter (E : ZMod q → ℂ) (B : ℝ) :
    markedMass flag (clippedSource E B) ≤ 1 / 4 :=
  loadSource_flag_le_quarter _ (fun _ => clip_normSq _)

theorem clippedSource_eq_excessSource (E : ZMod q → ℂ) (B : ℝ)
    (h : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4) :
    clippedSource E B = excessSource E B := by
  unfold clippedSource excessSource
  congr 1
  funext k
  exact clip_eq _ (h k)

/-- Apply inverse QFT to the flag-one branch, as a controlled unitary would. -/
noncomputable def outputFlag (v : State (ZMod q × Bool)) : ZMod q → ℂ :=
  inverseQFT (fun k => v (k, true))

theorem flagMass_eq (v : State (ZMod q × Bool)) :
    markedMass flag v = mass (fun k => v (k, true)) := by
  unfold markedMass flag mass
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero]

theorem outputFlag_mass (v : State (ZMod q × Bool)) :
    mass (outputFlag v) = markedMass flag v := by
  rw [outputFlag, inverseQFT_mass, flagMass_eq]

noncomputable def collisionMass (collision : ZMod q → Bool) (v : State (ZMod q × Bool)) : ℝ :=
  ∑ r, if collision r then Complex.normSq (outputFlag v r) else 0

noncomputable def randomizedCollision (collision : ZMod q → Bool)
    (source : State (ZMod q × Bool)) (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, collisionMass collision (run source flag j)) / L

/-- Exact final flagged amplitudes of the executed sampler at the correct scale. -/
theorem outputFlag_run (E : ZMod q → ℂ) (B : ℝ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp : 0 < markedMass flag (clippedSource E B)) (j : ℕ) :
    outputFlag (run (clippedSource E B) flag j) =
      (((Real.sin (((2 : ℝ) * j + 1) * sourceAngle (clippedSource E B) flag) /
          Real.sqrt (markedMass flag (clippedSource E B)) : ℝ) : ℂ) /
          (4 * B : ℂ)) • E := by
  let c : ℂ := ((Real.sin (((2 : ℝ) * j + 1) *
      sourceAngle (clippedSource E B) flag) /
        Real.sqrt (markedMass flag (clippedSource E B)) : ℝ) : ℂ)
  have hsource : (fun k => run (clippedSource E B) flag j (k, true)) =
      c • (fun k => clippedSource E B (k, true)) := by
    funext k
    exact run_marked_amplitude _ _ (clippedSource_mass E B) hp
      ((clippedSource_flag_le_quarter E B).trans_lt (by norm_num)) j (k, true) rfl
  have hinv : inverseQFT (fun k => clippedSource E B (k, true)) =
      fun r => E r / (4 * B : ℂ) := by
    rw [clippedSource_eq_excessSource E B hinactive, inverseQFT_loaded_flag]
  rw [outputFlag, hsource, inverseQFT_smul, hinv]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  change c * (E r / (4 * B : ℂ)) = c / (4 * B : ℂ) * E r
  ring

/-- The same execution puts at least half its successful mass on collision values. -/
theorem collisionMass_run_lower (E : ZMod q → ℂ) (B : ℝ)
    (collision : ZMod q → Bool)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp : 0 < markedMass flag (clippedSource E B))
    (hcollision : (∑ r, Complex.normSq (E r)) / 2 ≤
      ∑ r, if collision r then Complex.normSq (E r) else 0) (j : ℕ) :
    markedMass flag (run (clippedSource E B) flag j) / 2 ≤
      collisionMass collision (run (clippedSource E B) flag j) := by
  let c : ℂ := ((Real.sin (((2 : ℝ) * j + 1) *
      sourceAngle (clippedSource E B) flag) /
        Real.sqrt (markedMass flag (clippedSource E B)) : ℝ) : ℂ) / (4 * B : ℂ)
  have hout : outputFlag (run (clippedSource E B) flag j) = c • E :=
    outputFlag_run E B hinactive hp j
  rw [← outputFlag_mass, collisionMass, hout]
  unfold mass
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
  have hsum : (∑ r, if collision r then Complex.normSq c * Complex.normSq (E r) else 0) =
      Complex.normSq c * ∑ r, if collision r then Complex.normSq (E r) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    cases collision r <;> simp
  rw [hsum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hcollision (Complex.normSq_nonneg c)]

/-- Composed ideal execution theorem for a clipped Fourier source and uniform cap. -/
theorem randomized_collision_cap (E : ZMod q → ℂ) (B p₀ : ℝ)
    (collision : ZMod q → Bool) (L : ℕ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp₀ : 0 < p₀) (hlower : p₀ ≤ markedMass flag (clippedSource E B))
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * p₀))
    (hcollision : (∑ r, Complex.normSq (E r)) / 2 ≤
      ∑ r, if collision r then Complex.normSq (E r) else 0) :
    (1 : ℝ) / 8 ≤ randomizedCollision collision (clippedSource E B) L := by
  have hp : 0 < markedMass flag (clippedSource E B) := hp₀.trans_le hlower
  have hsuccess := randomized_source_cap (clippedSource E B) flag
    (clippedSource_mass E B) p₀ L hp₀ hlower
    (clippedSource_flag_le_quarter E B) hcap
  have hL : (0 : ℝ) < L := by
    by_contra h
    have : L = 0 := by exact_mod_cast (le_antisymm (le_of_not_gt h) (Nat.cast_nonneg L))
    norm_num [this] at hcap
  have hsum := Finset.sum_le_sum (s := Finset.range L)
    (fun j _ => collisionMass_run_lower E B collision hinactive hp hcollision j)
  rw [← Finset.sum_div] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hL.le
  rw [div_right_comm] at hdiv
  unfold randomizedSuccess at hsuccess
  unfold randomizedCollision
  linarith

variable {X : Type*} [Fintype X]

noncomputable def isCollision (σ : X → ZMod q) (r : ZMod q) : Bool :=
  decide (2 ≤ ExcessFourier.multiplicity σ r)

noncomputable def samplerSource (σ : X → ZMod q) (B : ℝ) : State (ZMod q × Bool) :=
  clippedSource (ExcessFourier.excessProfile σ) B

noncomputable def samplerCollisionProbability (σ : X → ZMod q) (B : ℝ) (L : ℕ) : ℝ :=
  randomizedCollision (isCollision σ) (samplerSource σ B) L

theorem correct_scale_unclipped (σ : X → ZMod q) (B : ℝ)
    (hqX : q ≤ Fintype.card X) (hB : 0 < B)
    (hFB : (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ) ≤ B) :
    ∀ k, Complex.normSq (fourierAmplitudes (ExcessFourier.excessProfile σ) B k) ≤ 1 / 4 := by
  intro k
  have h := FourierBounds.scaled_coefficient_bound σ hqX hB hFB k
  have heq : fourierAmplitudes (ExcessFourier.excessProfile σ) B k =
      ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ) k /
        ((4 * B : ℝ) : ℂ) := by simp only [fourierAmplitudes, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [heq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (ExcessFourier.fourierPlus (ExcessFourier.excessProfile σ) k /
    ((4 * B : ℝ) : ℂ))]

theorem correct_scale_flag_lower (σ : X → ZMod q) (B : ℝ)
    (hqX : q ≤ Fintype.card X) (hB : 0 < B)
    (hFB : (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ) ≤ B)
    (hBF : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ)) :
    1 / (64 * B) ≤ markedMass flag (samplerSource σ B) := by
  rw [samplerSource, clippedSource_eq_excessSource _ _
    (correct_scale_unclipped σ B hqX hB hFB), excessSource_flag_mass _ _ hB.ne']
  have he := FourierBounds.profileEnergy_ge_excess σ
  change (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ) ≤
    ∑ r, Complex.normSq (ExcessFourier.excessProfile σ r) at he
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 64 * B)
    (by positivity : (0 : ℝ) < 16 * B ^ 2)).2
  have hBE : B ≤ 2 * ∑ r, Complex.normSq (ExcessFourier.excessProfile σ r) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hBE hB.le]

/-- Input-instantiated ideal algorithm theorem. The source is explicitly loaded
from actual Fourier representation counts; all success hypotheses are discharged
from pigeonhole excess and the supplied guess, except the explicit iteration cap.
-/
theorem sampler_collision_lower_bound (σ : X → ZMod q) (B : ℝ) (L : ℕ)
    (hqX : q ≤ Fintype.card X)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ))
    (hB : 0 < B)
    (hFB : (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ) ≤ B)
    (hBF : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ))
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * (1 / (64 * B)))) :
    (1 : ℝ) / 8 ≤ samplerCollisionProbability σ B L := by
  apply randomized_collision_cap (ExcessFourier.excessProfile σ) B (1 / (64 * B))
    (isCollision σ) L (correct_scale_unclipped σ B hqX hB hFB)
    (by positivity) (correct_scale_flag_lower σ B hqX hB hFB hBF) hcap
  have hc := IdealSampler.collision_ratio_at_least_half σ hqX hF
  have he := IdealSampler.profileEnergy_pos σ hF
  change 0 < ∑ r, Complex.normSq (ExcessFourier.excessProfile σ r) at he
  have hnum := (le_div_iff₀ he).1 hc
  simpa only [isCollision, decide_eq_true_eq, div_eq_mul_inv, one_mul, mul_comm] using hnum

/-- A fixed cap computed from B alone. No unknown success probability is read. -/
noncomputable def iterationCap (B : ℝ) : ℕ :=
  Nat.ceil (1 / Real.sqrt (3 * (1 / (64 * B))))

theorem iterationCap_valid (B : ℝ) (hB : 0 < B) :
    1 ≤ (iterationCap B : ℝ) * Real.sqrt (3 * (1 / (64 * B))) := by
  have hr : 0 < Real.sqrt (3 * (1 / (64 * B))) := Real.sqrt_pos.2 (by positivity)
  have h := Nat.le_ceil (1 / Real.sqrt (3 * (1 / (64 * B))))
  have hm := mul_le_mul_of_nonneg_right h hr.le
  simpa only [iterationCap, div_mul_cancel₀ _ hr.ne'] using hm

/-- A quantitative iteration count, rather than an abstract success oracle. -/
theorem iterationCap_bound (B : ℝ) (hB : 0 < B) :
    (iterationCap B : ℝ) < 8 * Real.sqrt B + 1 := by
  have harg : 1 / Real.sqrt (3 * (1 / (64 * B))) = Real.sqrt (64 * B / 3) := by
    rw [one_div, ← Real.sqrt_inv]
    congr 1
    field_simp
  have hs : Real.sqrt (64 * B / 3) ≤ 8 * Real.sqrt B := by
    calc
      _ ≤ Real.sqrt (64 * B) := Real.sqrt_le_sqrt (by linarith)
      _ = 8 * Real.sqrt B := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]; norm_num
  unfold iterationCap
  rw [harg]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).trans_le (by linarith)

/-- Fully specified capped ideal Fourier sampler on a strict pigeonhole input. -/
theorem capped_sampler_collision (σ : X → ZMod q) (B : ℝ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ) ≤ B)
    (hBF : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity σ) : ℝ)) :
    mass (samplerSource σ B) = 1 ∧
      (1 : ℝ) / 8 ≤ samplerCollisionProbability σ B (iterationCap B) := by
  exact ⟨clippedSource_mass _ _, sampler_collision_lower_bound σ B (iterationCap B)
    hqX.le (IdealSampler.excess_pos_of_pigeonhole σ hqX) hB hFB hBF
    (iterationCap_valid B hB)⟩

/-- An executable integer cap, computed solely from the integer guess. -/
def naturalIterationCap (B : ℕ) : ℕ := 2 ^ Nat.log2 (16 * (Nat.sqrt B + 1))

/-- A fixed number of fair random bits samples the cap exactly. -/
theorem naturalIterationCap_power_two (B : ℕ) :
    ∃ bits, naturalIterationCap B = 2 ^ bits := ⟨_, rfl⟩

theorem naturalIterationCap_rounding (B : ℕ) :
    naturalIterationCap B ≤ 16 * (Nat.sqrt B + 1) ∧
      16 * (Nat.sqrt B + 1) < 2 * naturalIterationCap B := by
  constructor
  · exact Nat.log2_self_le (by positivity)
  · have h := Nat.lt_log2_self (n := 16 * (Nat.sqrt B + 1))
    simpa only [naturalIterationCap, pow_succ, mul_comm] using h

theorem nat_sqrt_bounds (B : ℕ) :
    (Nat.sqrt B : ℝ) ≤ Real.sqrt B ∧ Real.sqrt B < (Nat.sqrt B : ℝ) + 1 := by
  have hl : (Nat.sqrt B : ℝ) ^ 2 ≤ B := by exact_mod_cast Nat.sqrt_le' B
  have hu : (B : ℝ) < ((Nat.sqrt B : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' B
  have hr := Real.sq_sqrt (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  have hn := Nat.cast_nonneg (Nat.sqrt B) (α := ℝ)
  constructor <;> nlinarith [Real.sqrt_nonneg (B : ℝ)]

theorem naturalIterationCap_bound (B : ℕ) (hB : 0 < B) :
    (naturalIterationCap B : ℝ) ≤ 32 * Real.sqrt B := by
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : 1 ≤ Real.sqrt B := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg B), Real.sqrt_nonneg (B : ℝ)]
  have hs := (nat_sqrt_bounds B).1
  have hcap : (naturalIterationCap B : ℝ) ≤ 16 * ((Nat.sqrt B : ℝ) + 1) := by
    exact_mod_cast (naturalIterationCap_rounding B).1
  linarith

theorem naturalIterationCap_valid (B : ℕ) (hB : 0 < B) :
    1 ≤ (naturalIterationCap B : ℝ) * Real.sqrt (3 * (1 / (64 * (B : ℝ)))) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hr : 0 < Real.sqrt (3 * (1 / (64 * (B : ℝ)))) := Real.sqrt_pos.2 (by positivity)
  have harg : 1 / Real.sqrt (3 * (1 / (64 * (B : ℝ)))) =
      Real.sqrt (64 * (B : ℝ) / 3) := by
    rw [one_div, ← Real.sqrt_inv]
    congr 1
    field_simp
  have hs : Real.sqrt (64 * (B : ℝ) / 3) ≤ 8 * Real.sqrt B := by
    calc
      _ ≤ Real.sqrt (64 * (B : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 8 * Real.sqrt B := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]; norm_num
  have hl : 1 / Real.sqrt (3 * (1 / (64 * (B : ℝ)))) ≤ (naturalIterationCap B : ℝ) := by
    rw [harg]
    have hn := (nat_sqrt_bounds B).2
    have hcap : 16 * ((Nat.sqrt B : ℝ) + 1) < 2 * (naturalIterationCap B : ℝ) := by
      exact_mod_cast (naturalIterationCap_rounding B).2
    nlinarith [Real.sqrt_nonneg (B : ℝ)]
  have hm := mul_le_mul_of_nonneg_right hl hr.le
  simpa only [div_mul_cancel₀ _ hr.ne'] using hm

/-- The explicit integer cap and the actual ideal sampler satisfy the same bound. -/
theorem natural_capped_sampler (σ : X → ZMod q) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    mass (samplerSource σ B) = 1 ∧
    (naturalIterationCap B : ℝ) ≤ 32 * Real.sqrt B ∧
    (1 : ℝ) / 8 ≤ samplerCollisionProbability σ B (naturalIterationCap B) := by
  refine ⟨clippedSource_mass _ _, naturalIterationCap_bound B hB, ?_⟩
  apply sampler_collision_lower_bound σ B (naturalIterationCap B) hqX.le
    (IdealSampler.excess_pos_of_pigeonhole σ hqX)
    (by exact_mod_cast hB) (by exact_mod_cast hFB) (by exact_mod_cast hBF)
    (naturalIterationCap_valid B hB)

end PESS.QuantumExcessExecution
