module

public import PESS.QuantumExcessExecution

@[expose] public section

/-!
# Power-of-two padding for the executed Fourier sampler

The quantum source register is `Fin R × Bool`; amplitudes at indices at
least q have flag amplitude zero. The inverse Fourier transform acts on
the first q indices. This module tracks the actual R-dependent flag mass
and the actual recursively amplified state.
-/

namespace PESS.QuantumPaddedExecution

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution

/-- A power-of-two register dimension, equal to q when q is already a power of two. -/
def sourceDimension (q : ℕ) : ℕ :=
  if q = 1 then 1 else 2 ^ (Nat.log2 (q - 1) + 1)

theorem sourceDimension_pos (q : ℕ) : 0 < sourceDimension q := by
  unfold sourceDimension
  split <;> positivity

instance sourceDimension_neZero (q : ℕ) : NeZero (sourceDimension q) :=
  ⟨(sourceDimension_pos q).ne'⟩

theorem sourceDimension_power_two (q : ℕ) : ∃ k, sourceDimension q = 2 ^ k := by
  unfold sourceDimension
  split
  · exact ⟨0, by norm_num⟩
  · exact ⟨_, rfl⟩

theorem sourceDimension_bounds (q : ℕ) [NeZero q] :
    q ≤ sourceDimension q ∧ sourceDimension q < 2 * q := by
  have hq := NeZero.pos q
  by_cases h1 : q = 1
  · subst q
    norm_num [sourceDimension]
  · have hpred : q - 1 ≠ 0 := by omega
    have hl := Nat.lt_log2_self (n := q - 1)
    have hu := Nat.log2_self_le hpred
    simp only [sourceDimension, h1, ↓reduceIte]
    constructor
    · omega
    · rw [pow_succ]
      have hpredlt : q - 1 < q := Nat.sub_lt hq (by norm_num)
      nlinarith

variable {q R : ℕ} [NeZero q] [NeZero R]

def prefixIndex (hqR : q ≤ R) (r : ZMod q) : Fin R :=
  ⟨r.val, lt_of_lt_of_le r.val_lt hqR⟩

noncomputable def pad (a : ZMod q → ℂ) (j : Fin R) : ℂ :=
  if j.val < q then a (j.val : ZMod q) else 0

omit [NeZero R] in
theorem pad_prefix (hqR : q ≤ R) (a : ZMod q → ℂ) (r : ZMod q) :
    pad a (prefixIndex hqR r) = a r := by
  simp only [pad, prefixIndex, r.val_lt, ↓reduceIte, ZMod.natCast_zmod_val]

omit [NeZero R] in
theorem sum_pad {M : Type*} [AddCommMonoid M] (hqR : q ≤ R) (f : ZMod q → M) :
    (∑ j : Fin R, if j.val < q then f (j.val : ZMod q) else 0) = ∑ r, f r := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => (j.val : ZMod q))
  · intro j hj
    exact Finset.mem_univ _
  · intro i hi j hj hij
    apply Fin.ext
    have hiq := (Finset.mem_filter.mp hi).2
    have hjq := (Finset.mem_filter.mp hj).2
    have hv := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hiq, Nat.mod_eq_of_lt hjq] using hv
  · intro r hr
    exact ⟨prefixIndex hqR r, by simp [prefixIndex, r.val_lt], by simp [prefixIndex]⟩
  · intro j hj
    rfl

omit [NeZero R] in
theorem pad_mass (hqR : q ≤ R) (a : ZMod q → ℂ) :
    (∑ j : Fin R, Complex.normSq (pad a j)) = ∑ r, Complex.normSq (a r) := by
  have hterm (j : Fin R) : Complex.normSq (pad a j) =
      if j.val < q then Complex.normSq (a (j.val : ZMod q)) else 0 := by
    unfold pad
    split <;> simp
  simp_rw [hterm]
  exact sum_pad hqR (fun r => Complex.normSq (a r))

omit [NeZero R] in
theorem sum_prefix {M : Type*} [AddCommMonoid M] (hqR : q ≤ R) (f : Fin R → M) :
    (∑ j : Fin R, if j.val < q then f j else 0) = ∑ r, f (prefixIndex hqR r) := by
  have hterm (j : Fin R) : (if j.val < q then f j else 0) =
      if j.val < q then f (prefixIndex hqR (j.val : ZMod q)) else 0 := by
    by_cases hj : j.val < q
    · have hi : prefixIndex hqR (j.val : ZMod q) = j := by
        apply Fin.ext
        simp [prefixIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      simp [hj, hi]
    · simp [hj]
  calc
    _ = ∑ j : Fin R, if j.val < q then f (prefixIndex hqR (j.val : ZMod q)) else 0 :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := sum_pad hqR (fun r => f (prefixIndex hqR r))

/-- The inverse q-QFT on the genuine prefix, and identity on padded indices. -/
noncomputable def prefixQFT (hqR : q ≤ R) (v : Fin R → ℂ) : Fin R → ℂ :=
  fun j => if j.val < q then
    inverseQFT (fun r => v (prefixIndex hqR r)) (j.val : ZMod q) else v j

omit [NeZero R] in
theorem prefixQFT_prefix (hqR : q ≤ R) (v : Fin R → ℂ) (r : ZMod q) :
    prefixQFT hqR v (prefixIndex hqR r) = inverseQFT (fun r => v (prefixIndex hqR r)) r := by
  simp [prefixQFT, prefixIndex, r.val_lt]

omit [NeZero R] in
theorem prefix_mass_decomposition (hqR : q ≤ R) (v : Fin R → ℂ) :
    mass v =
      (∑ r : ZMod q, Complex.normSq (v (prefixIndex hqR r))) +
      ∑ j : Fin R, if j.val < q then 0 else Complex.normSq (v j) := by
  rw [← sum_prefix hqR (fun j => Complex.normSq (v j)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split <;> simp

omit [NeZero R] in
/-- The prefix operation is norm preserving on every state, not just the source. -/
theorem prefixQFT_mass (hqR : q ≤ R) (v : Fin R → ℂ) :
    mass (prefixQFT hqR v) = mass v := by
  rw [prefix_mass_decomposition hqR, prefix_mass_decomposition hqR]
  congr 1
  · simp_rw [prefixQFT_prefix]
    exact inverseQFT_mass _
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j.val < q <;> simp [h, prefixQFT]

/-- Apply the prefix Fourier operation only when the flag is one. -/
noncomputable def controlledQFT (hqR : q ≤ R) (v : State (Fin R × Bool)) :
    State (Fin R × Bool) :=
  fun x => if x.2 then prefixQFT hqR (fun j => v (j, true)) x.1 else v x

omit [NeZero R] in
theorem controlledQFT_mass (hqR : q ≤ R) (v : State (Fin R × Bool)) :
    mass (controlledQFT hqR v) = mass v := by
  unfold mass controlledQFT
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
  congr 1
  exact prefixQFT_mass hqR _

def paddedFlag (x : Fin R × Bool) : Bool := x.2

noncomputable def load (a : Fin R → ℂ) : State (Fin R × Bool) :=
  fun x => if x.2 then a x.1 / (Real.sqrt R : ℂ)
    else (Real.sqrt (1 - Complex.normSq (a x.1)) : ℂ) / (Real.sqrt R : ℂ)

theorem load_mass (a : Fin R → ℂ) (ha : ∀ j, Complex.normSq (a j) ≤ 1) :
    mass (load a) = 1 := by
  unfold mass load
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Complex.normSq_div]
  simp only [sqrt_q_normSq]
  simp only [Complex.normSq_ofReal]
  have hterm (j : Fin R) : Complex.normSq (a j) / (R : ℝ) +
      Real.sqrt (1 - Complex.normSq (a j)) * Real.sqrt (1 - Complex.normSq (a j)) /
        (R : ℝ) = 1 / (R : ℝ) := by
    rw [Real.mul_self_sqrt (sub_nonneg.mpr (ha j))]
    ring
  simp_rw [hterm]
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  simp [hR]

omit [NeZero R] in
theorem load_flag_mass (a : Fin R → ℂ) :
    markedMass paddedFlag (load a) = (∑ j, Complex.normSq (a j)) / R := by
  unfold markedMass paddedFlag load
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero,
    Complex.normSq_div, sqrt_q_normSq]
  rw [Finset.sum_div]

noncomputable def source (E : ZMod q → ℂ) (B : ℝ) : State (Fin R × Bool) :=
  load (pad (fun r => clip (fourierAmplitudes E B r)))

omit [NeZero R] in
theorem source_coefficient_bound (E : ZMod q → ℂ) (B : ℝ) (j : Fin R) :
    Complex.normSq (pad (fun r => clip (fourierAmplitudes E B r)) j) ≤ 1 / 4 := by
  unfold pad
  split
  · exact clip_normSq _
  · norm_num

theorem source_mass (E : ZMod q → ℂ) (B : ℝ) : mass (source (R := R) E B) = 1 := by
  apply load_mass
  intro j
  exact (source_coefficient_bound E B j).trans (by norm_num)

theorem source_flag_upper (E : ZMod q → ℂ) (B : ℝ) :
    markedMass paddedFlag (source (R := R) E B) ≤ 1 / 4 := by
  rw [source, load_flag_mass]
  apply (div_le_iff₀ (by exact_mod_cast (NeZero.pos R) : (0 : ℝ) < R)).2
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin R)))
    (fun j _ => source_coefficient_bound E B j)
  simpa [mul_comm] using h

omit [NeZero R] in
theorem source_padded_zero (E : ZMod q → ℂ) (B : ℝ) (j : Fin R) (hj : q ≤ j.val) :
    source E B (j, true) = 0 := by
  simp [source, load, pad, not_lt.mpr hj]

omit [NeZero R] in
theorem source_prefix (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4) (r : ZMod q) :
    source E B (prefixIndex hqR r, true) =
      ExcessFourier.fourierPlus E r / ((4 * B : ℂ) * (Real.sqrt R : ℂ)) := by
  simp only [source, load, ↓reduceIte, pad_prefix]
  rw [clip_eq _ (hinactive r)]
  unfold fourierAmplitudes
  ring

omit [NeZero R] in
theorem source_flag_exact (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4) :
    markedMass paddedFlag (source (R := R) E B) =
      ∑ k : ZMod q, Complex.normSq
        (ExcessFourier.fourierPlus E k / ((4 * B * Real.sqrt R : ℝ) : ℂ)) := by
  rw [source, load_flag_mass, pad_mass hqR]
  simp_rw [clip_eq _ (hinactive _)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [fourierAmplitudes, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.normSq_div, Complex.normSq_mul, sqrt_q_normSq]
  ring

/-- Restrict the flagged state to the q genuine indices and apply the inverse QFT. -/
noncomputable def output (hqR : q ≤ R) (v : State (Fin R × Bool)) : ZMod q → ℂ :=
  inverseQFT (fun r => v (prefixIndex hqR r, true))

omit [NeZero R] in
theorem controlledQFT_output (hqR : q ≤ R) (v : State (Fin R × Bool)) (r : ZMod q) :
    controlledQFT hqR v (prefixIndex hqR r, true) = output hqR v r := by
  simp only [controlledQFT, ↓reduceIte, prefixQFT_prefix, output]

omit [NeZero R] in
theorem output_source (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4) :
    output hqR (source (R := R) E B) =
      ((Real.sqrt q : ℂ) / ((4 * B : ℂ) * (Real.sqrt R : ℂ))) • E := by
  have hs : (fun r => source (R := R) E B (prefixIndex hqR r, true)) =
      (((4 * B : ℂ) * (Real.sqrt R : ℂ))⁻¹) • ExcessFourier.fourierPlus E := by
    funext r
    rw [source_prefix hqR E B hinactive]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [output, hs, inverseQFT_smul, inverseQFT_fourierPlus]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero R] in
theorem flagged_sum (v : State (Fin R × Bool)) :
    markedMass paddedFlag v = ∑ j : Fin R, Complex.normSq (v (j, true)) := by
  unfold markedMass paddedFlag
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, add_zero]

omit [NeZero R] in
theorem output_mass_le_flag (hqR : q ≤ R) (v : State (Fin R × Bool)) :
    mass (output hqR v) ≤ markedMass paddedFlag v := by
  rw [output, inverseQFT_mass, flagged_sum]
  change (∑ r : ZMod q, Complex.normSq (v (prefixIndex hqR r, true))) ≤ _
  rw [← sum_prefix hqR (fun j => Complex.normSq (v (j, true)))]
  apply Finset.sum_le_sum
  intro j hj
  split
  · rfl
  · exact Complex.normSq_nonneg _

omit [NeZero R] in
theorem restricted_mass (hqR : q ≤ R) (v : State (Fin R × Bool))
    (hzero : ∀ j : Fin R, q ≤ j.val → v (j, true) = 0) :
    (∑ r : ZMod q, Complex.normSq (v (prefixIndex hqR r, true))) =
      markedMass paddedFlag v := by
  rw [flagged_sum]
  have hterm (j : Fin R) : Complex.normSq (v (j, true)) =
      if j.val < q then
        Complex.normSq (v (prefixIndex hqR (j.val : ZMod q), true)) else 0 := by
    by_cases hj : j.val < q
    · have hi : prefixIndex hqR (j.val : ZMod q) = j := by
        apply Fin.ext
        simp [prefixIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      simp [hj, hi]
    · simp [hj, hzero j (not_lt.mp hj)]
  exact (sum_pad hqR (fun r => Complex.normSq (v (prefixIndex hqR r, true)))).symm.trans
    (Finset.sum_congr rfl (fun j _ => (hterm j).symm))

theorem run_padded_zero (E : ZMod q → ℂ) (B : ℝ)
    (hp : 0 < markedMass paddedFlag (source (R := R) E B)) (n : ℕ)
    (j : Fin R) (hj : q ≤ j.val) :
    run (source (R := R) E B) paddedFlag n (j, true) = 0 := by
  rw [run_marked_amplitude _ _ (source_mass E B) hp
    ((source_flag_upper E B).trans_lt (by norm_num)) n (j, true) rfl,
    source_padded_zero E B j hj, mul_zero]

theorem output_run_mass (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (hp : 0 < markedMass paddedFlag (source (R := R) E B)) (n : ℕ) :
    mass (output hqR (run (source (R := R) E B) paddedFlag n)) =
      markedMass paddedFlag (run (source (R := R) E B) paddedFlag n) := by
  rw [output, inverseQFT_mass]
  exact restricted_mass hqR _ (run_padded_zero E B hp n)

theorem output_run (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp : 0 < markedMass paddedFlag (source (R := R) E B)) (n : ℕ) :
    output hqR (run (source (R := R) E B) paddedFlag n) =
      (((Real.sin (((2 : ℝ) * n + 1) * sourceAngle (source (R := R) E B) paddedFlag) /
          Real.sqrt (markedMass paddedFlag (source (R := R) E B)) : ℝ) : ℂ) *
        ((Real.sqrt q : ℂ) / ((4 * B : ℂ) * (Real.sqrt R : ℂ)))) • E := by
  let c : ℂ := ((Real.sin (((2 : ℝ) * n + 1) *
      sourceAngle (source (R := R) E B) paddedFlag) /
      Real.sqrt (markedMass paddedFlag (source (R := R) E B)) : ℝ) : ℂ)
  have hrun : (fun r => run (source (R := R) E B) paddedFlag n (prefixIndex hqR r, true)) =
      c • (fun r => source (R := R) E B (prefixIndex hqR r, true)) := by
    funext r
    exact run_marked_amplitude _ _ (source_mass E B) hp
      ((source_flag_upper E B).trans_lt (by norm_num)) n (prefixIndex hqR r, true) rfl
  rw [output, hrun, inverseQFT_smul]
  have hout := output_source hqR E B hinactive
  unfold output at hout
  rw [hout]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  change c * (_ * E r) = (c * _) * E r
  ring

noncomputable def collisionMass (hqR : q ≤ R) (collision : ZMod q → Bool)
    (v : State (Fin R × Bool)) : ℝ :=
  ∑ r, if collision r then Complex.normSq (output hqR v r) else 0

noncomputable def randomizedCollision (hqR : q ≤ R) (collision : ZMod q → Bool)
    (src : State (Fin R × Bool)) (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, collisionMass hqR collision (run src paddedFlag j)) / L

theorem collisionMass_run_lower (hqR : q ≤ R) (E : ZMod q → ℂ) (B : ℝ)
    (collision : ZMod q → Bool)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp : 0 < markedMass paddedFlag (source (R := R) E B))
    (hcollision : (∑ r, Complex.normSq (E r)) / 2 ≤
      ∑ r, if collision r then Complex.normSq (E r) else 0) (n : ℕ) :
    markedMass paddedFlag (run (source (R := R) E B) paddedFlag n) / 2 ≤
      collisionMass hqR collision (run (source (R := R) E B) paddedFlag n) := by
  let c : ℂ := ((Real.sin (((2 : ℝ) * n + 1) *
      sourceAngle (source (R := R) E B) paddedFlag) /
      Real.sqrt (markedMass paddedFlag (source (R := R) E B)) : ℝ) : ℂ) *
      ((Real.sqrt q : ℂ) / ((4 * B : ℂ) * (Real.sqrt R : ℂ)))
  have hout : output hqR (run (source (R := R) E B) paddedFlag n) = c • E :=
    output_run hqR E B hinactive hp n
  rw [← output_run_mass hqR E B hp n, collisionMass, hout]
  unfold mass
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
  have hs : (∑ r, if collision r then Complex.normSq c * Complex.normSq (E r) else 0) =
      Complex.normSq c * ∑ r, if collision r then Complex.normSq (E r) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    cases collision r <;> simp
  rw [hs, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hcollision (Complex.normSq_nonneg c)]

theorem randomized_collision_cap (hqR : q ≤ R) (E : ZMod q → ℂ) (B p₀ : ℝ)
    (collision : ZMod q → Bool) (L : ℕ)
    (hinactive : ∀ k, Complex.normSq (fourierAmplitudes E B k) ≤ 1 / 4)
    (hp₀ : 0 < p₀) (hlower : p₀ ≤ markedMass paddedFlag (source (R := R) E B))
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * p₀))
    (hcollision : (∑ r, Complex.normSq (E r)) / 2 ≤
      ∑ r, if collision r then Complex.normSq (E r) else 0) :
    (1 : ℝ) / 8 ≤ randomizedCollision hqR collision (source (R := R) E B) L := by
  have hp : 0 < markedMass paddedFlag (source (R := R) E B) := hp₀.trans_le hlower
  have hsuccess := randomized_source_cap (source (R := R) E B) paddedFlag
    (source_mass E B) p₀ L hp₀ hlower (source_flag_upper E B) hcap
  have hL : (0 : ℝ) < L := by
    by_contra h
    have : L = 0 := by exact_mod_cast (le_antisymm (le_of_not_gt h) (Nat.cast_nonneg L))
    norm_num [this] at hcap
  have hs := Finset.sum_le_sum (s := Finset.range L)
    (fun n _ => collisionMass_run_lower hqR E B collision hinactive hp hcollision n)
  rw [← Finset.sum_div] at hs
  have hdiv := div_le_div_of_nonneg_right hs hL.le
  rw [div_right_comm] at hdiv
  unfold randomizedSuccess at hsuccess
  unfold randomizedCollision
  linarith

variable {X : Type*} [Fintype X]

/-- The padded sampler has the same constant success and computable square-root cap. -/
theorem padded_sampler_collision (hqR : q ≤ R) (hRq : R ≤ 2 * q)
    (σ : X → ZMod q) (B : ℕ) (hqX : q ≤ Fintype.card X)
    (hF : 0 < ExcessProfile.excess (ExcessFourier.multiplicity σ)) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    mass (source (R := R) (ExcessFourier.excessProfile σ) B) = 1 ∧
    (naturalIterationCap B : ℝ) ≤ 32 * Real.sqrt B ∧
    (1 : ℝ) / 8 ≤ randomizedCollision hqR (isCollision σ)
      (source (R := R) (ExcessFourier.excessProfile σ) B) (naturalIterationCap B) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hinactive := correct_scale_unclipped σ B hqX hBr (by exact_mod_cast hFB)
  refine ⟨source_mass _ _, naturalIterationCap_bound B hB, ?_⟩
  apply randomized_collision_cap hqR (ExcessFourier.excessProfile σ) B (1 / (64 * B))
    (isCollision σ) (naturalIterationCap B) hinactive (by positivity) ?_
    (naturalIterationCap_valid B hB) ?_
  · rw [source_flag_exact hqR _ _ hinactive]
    exact FourierBounds.actual_flag_lower_bound σ hBr
      (by exact_mod_cast NeZero.pos R) (by exact_mod_cast hRq) (by exact_mod_cast hBF)
  · have hc := IdealSampler.collision_ratio_at_least_half σ hqX hF
    have he := IdealSampler.profileEnergy_pos σ hF
    change 0 < ∑ r, Complex.normSq (ExcessFourier.excessProfile σ r) at he
    have hnum := (le_div_iff₀ he).1 hc
    simpa only [isCollision, decide_eq_true_eq, div_eq_mul_inv, one_mul, mul_comm] using hnum

end PESS.QuantumPaddedExecution
