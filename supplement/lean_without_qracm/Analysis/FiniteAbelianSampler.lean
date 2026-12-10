import Analysis.FiniteAbelianExcess
import PESS.QuantumExcessExecution

/-! Exact character-register execution of the excess sampler for additive lists.
The source evaluates a product over the supplied lists. A fair random iteration
count drives the reflection circuit, then inverse character Fourier measurement
produces a group element. The last theorem counts amplification rounds. -/

namespace PESS.FiniteAbelianSampler

open scoped BigOperators
open QuantumAmplification FiniteAbelianExcess
noncomputable section
open Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Dual (G : Type*) [AddCommGroup G] := AddChar G ℂ

def inverse (z : Dual G → ℂ) (v : G) : ℂ :=
  (∑ χ, (starRingEnd ℂ) (χ v) * z χ) / (Real.sqrt (Fintype.card G) : ℂ)

theorem inverse_smul (c : ℂ) (z : Dual G → ℂ) : inverse (c • z) = c • inverse z := by
  funext v
  simp only [inverse, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  ring

private theorem root_norm (n : ℕ) : Complex.normSq (Real.sqrt n : ℂ) = n := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg n)]

theorem inverse_mass (z : Dual G → ℂ) : mass (inverse z) = mass z := by
  let w (χ : Dual G) := (starRingEnd ℂ) (z χ)
  have summand (v : G) : (∑ χ, (starRingEnd ℂ) (χ v) * z χ) =
      (starRingEnd ℂ) (transform w (AddChar.doubleDualEquiv v)) := by
    simp [transform, w, map_sum, AddChar.coe_doubleDualEquiv]
  have h := (AddChar.doubleDualEquiv (α := G)).toEquiv.sum_comp
    (fun ξ => Complex.normSq (transform w ξ))
  have card : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass inverse
  simp_rw [summand, Complex.normSq_div, Complex.normSq_conj, root_norm]
  change (∑ i, Complex.normSq (transform w (AddChar.doubleDualEquiv i))) = _ at h
  rw [← Finset.sum_div, h, parseval, AddChar.card_eq]
  simp [w, card]

theorem inverse_transform (f : G → ℂ) :
    inverse (transform f) = (Real.sqrt (Fintype.card G) : ℂ) • f := by
  funext v
  rw [inverse, inverse_sum]
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (Real.sqrt (Fintype.card G) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  have hs : (Real.sqrt (Fintype.card G) : ℂ)^2 = Fintype.card G := by
    exact_mod_cast Real.sq_sqrt pos.le
  change _ = (Real.sqrt (Fintype.card G) : ℂ) * f v
  field_simp
  linear_combination -(f v) * hs

def coefficient (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (χ : Dual G) : ℂ :=
  if χ = 0 then ((∏ i, d i : ℕ) : ℂ) - Fintype.card G
  else ∏ i, ∑ j : Fin (d i), χ (a i j)

def amplitudes (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (B : ℕ) (χ : Dual G) : ℂ :=
  QuantumExcessExecution.clip (coefficient d a χ / (4 * (B : ℂ)))

def source (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (B : ℕ) : State (Dual G × Bool) :=
  fun x => (if x.2 then amplitudes d a B x.1
    else (Real.sqrt (1 - Complex.normSq (amplitudes d a B x.1)) : ℂ)) /
      (Real.sqrt (Fintype.card G) : ℂ)

def flag (x : Dual G × Bool) : Bool := x.2

omit [DecidableEq ι] in
theorem source_mass (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (B : ℕ) : mass (source d a B) = 1 := by
  have h (χ : Dual G) := QuantumExcessExecution.clip_normSq (coefficient d a χ / (4*(B:ℂ)))
  have ht (χ : Dual G) : 0 ≤ 1 - Complex.normSq (amplitudes d a B χ) := by
    have H := h χ
    change Complex.normSq (amplitudes d a B χ) ≤ 1/4 at H
    linarith
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass source
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (ht _), ← add_div]
  simp [hn]

omit [DecidableEq ι] in
theorem flag_mass (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (B : ℕ) :
    markedMass flag (source d a B) = (∑ χ, Complex.normSq (amplitudes d a B χ)) / Fintype.card G := by
  unfold markedMass flag source
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    add_zero, Complex.normSq_div, root_norm, Finset.sum_div]

omit [DecidableEq ι] in
theorem flag_upper (d : ι → ℕ) (a : ∀ i, Fin (d i) → G) (B : ℕ) :
    markedMass flag (source d a B) ≤ 1 / 4 := by
  rw [flag_mass]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (χ : Dual G) _ =>
    QuantumExcessExecution.clip_normSq (coefficient d a χ / (4*(B:ℂ))))
  simpa [amplitudes, mul_comm] using h

variable (d : ι → ℕ) (a : ∀ i, Fin (d i) → G)

abbrev counts := multiplicity (value d a)
abbrev surplus := ExcessProfile.excess (counts d a)

private theorem populated (hM : Fintype.card G ≤ ∏ i, d i) :
    Fintype.card G ≤ ExcessProfile.population (counts d a) := by
  have fiber (v : G) : counts d a v = ∑ x, if value d a x = v then 1 else 0 := by
    simp [counts, FiniteAbelianExcess.multiplicity]
  unfold ExcessProfile.population
  simp_rw [fiber]
  rw [Finset.sum_comm]
  simpa using hM

theorem correct_amplitude (B : ℕ) (hB : 0 < B) (hM : Fintype.card G ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) (χ : Dual G) :
    amplitudes d a B χ = transform (profile (counts d a)) χ / (4*(B:ℂ)) := by
  have c := cancellation d a χ
  change transform (profile (counts d a)) χ = coefficient d a χ at c
  rw [amplitudes, ← c]
  apply QuantumExcessExecution.clip_eq
  have bound := transform_bound (counts d a) (populated d a hM) χ
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have lo' : (surplus d a : ℝ) ≤ B := by exact_mod_cast lo
  change _ ≤ 2 * (surplus d a : ℝ) at bound
  rw [Complex.normSq_eq_norm_sq, norm_div, norm_mul]
  simp only [Complex.norm_natCast, Complex.norm_ofNat]
  have hn := (div_le_iff₀ (by positivity : 0 < 4*(B:ℝ))).2
      (show ‖transform (profile (counts d a)) χ‖ ≤ (1/2:ℝ)*(4*B) by linarith)
  nlinarith [sq_nonneg (‖transform (profile (counts d a)) χ‖ / (4*B)),
    div_nonneg (norm_nonneg (transform (profile (counts d a)) χ)) (by positivity : (0:ℝ)≤4*B)]

private theorem profile_total : (∑ v, Complex.normSq (profile (counts d a) v)) =
    ExcessProfile.energy (counts d a) := by
  simp [profile, ExcessProfile.energy, Complex.normSq_apply, pow_two]

theorem flag_correct (B : ℕ) (hB : 0 < B) (hM : Fintype.card G ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) :
    markedMass flag (source d a B) = ExcessProfile.energy (counts d a) / (16*(B:ℝ)^2) := by
  rw [flag_mass]
  simp_rw [correct_amplitude d a B hB hM lo, Complex.normSq_div]
  rw [← Finset.sum_div, parseval, profile_total]
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp [Complex.normSq_mul, Complex.normSq_natCast]
  field_simp
  ring

/-- The measured flag-one amplitudes after a particular number of Grover rounds. -/
def output (B j : ℕ) : G → ℂ :=
  inverse (fun χ => run (source d a B) flag j (χ,true))

theorem output_scale (B : ℕ) (hB : 0 < B) (hM : Fintype.card G ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) (hp : 0 < markedMass flag (source d a B)) (j : ℕ) :
    ∃ c : ℂ, output d a B j = c • profile (counts d a) := by
  let s := source d a B
  let factor : ℂ := ((Real.sin (((2:ℝ)*j+1)*sourceAngle s flag) /
    Real.sqrt (markedMass flag s) : ℝ) : ℂ)
  let den : ℂ := (4*(B:ℂ)) * (Real.sqrt (Fintype.card G) : ℂ)
  have h (χ : Dual G) : run s flag j (χ,true) = factor * s (χ,true) :=
    run_marked_amplitude s flag (source_mass d a B) hp ((flag_upper d a B).trans_lt (by norm_num))
      j (χ,true) rfl
  have sliced : (fun χ => run s flag j (χ,true)) =
      (factor / den) • transform (profile (counts d a)) := by
    funext χ
    rw [h]
    simp only [s, source, ↓reduceIte, correct_amplitude d a B hB hM lo, Pi.smul_apply, smul_eq_mul, den]
    ring
  refine ⟨factor / den * (Real.sqrt (Fintype.card G) : ℂ), ?_⟩
  change inverse (fun χ => run s flag j (χ,true)) = _
  rw [sliced,inverse_smul,inverse_transform,smul_smul]

omit [DecidableEq ι] in
theorem output_mass (B j : ℕ) :
    mass (output d a B j) = markedMass flag (run (source d a B) flag j) := by
  rw [output, inverse_mass]
  unfold markedMass flag mass
  simp [Fintype.sum_prod_type]

/-- The reported group element is zero on an unset flag. -/
def weight (B : ℕ) (v : G) : ℝ :=
  let L := QuantumExcessExecution.naturalIterationCap B
  (∑ j ∈ Finset.range L, (Complex.normSq (output d a B j v) +
    if v = 0 then 1 - mass (output d a B j) else 0)) / L

omit [DecidableEq ι] in
private theorem output_le_one (B j : ℕ) : mass (output d a B j) ≤ 1 := by
  rw [output_mass]
  exact (markedMass_le_mass _ _).trans_eq (run_mass_normalized _ _ (source_mass d a B) j)

omit [DecidableEq ι] in
theorem weight_nonneg (B : ℕ) (v : G) : 0 ≤ weight d a B v := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j _
  apply add_nonneg (Complex.normSq_nonneg _)
  split
  · exact sub_nonneg.mpr (output_le_one d a B j)
  · exact le_rfl

omit [DecidableEq ι] in
theorem weight_sum (B : ℕ) : ∑ v, weight d a B v = 1 := by
  let L := QuantumExcessExecution.naturalIterationCap B
  have pos : 0 < L := Nat.two_pow_pos _
  have hn : (L:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold weight
  rw [← Finset.sum_div, Finset.sum_comm]
  change (∑ j ∈ Finset.range L, _) / (L:ℝ) = 1
  have row (j : ℕ) : (∑ v, (Complex.normSq (output d a B j v) +
      if v = 0 then 1 - mass (output d a B j) else 0)) = 1 := by
    rw [Finset.sum_add_distrib]
    simp [mass]
  simp [row, hn]

theorem flagged_correct_guess (B : ℕ) (hB : 0 < B) (hM : Fintype.card G ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) (hi : B ≤ 2 * surplus d a) :
    (1:ℝ)/8 ≤ (∑ j ∈ Finset.range (QuantumExcessExecution.naturalIterationCap B),
      ∑ v, if 2 ≤ counts d a v then Complex.normSq (output d a B j v) else 0) / QuantumExcessExecution.naturalIterationCap B := by
  let L := QuantumExcessExecution.naturalIterationCap B
  have hF : 0 < surplus d a := by omega
  have hp := ExcessProfile.energy_pos (counts d a) hF
  have e : (surplus d a : ℝ) ≤ ExcessProfile.energy (counts d a) := by
    rw [ExcessProfile.energy_eq_positiveEnergy_add_holes]
    have he := ExcessProfile.excess_le_positiveEnergy (counts d a)
    exact_mod_cast he.trans (Nat.le_add_right _ (ExcessProfile.holes (counts d a)))
  have hr : (0:ℝ) < B := by exact_mod_cast hB
  have high : (B:ℝ) ≤ 2 * surplus d a := by exact_mod_cast hi
  have lower : 1/(64*(B:ℝ)) ≤ markedMass flag (source d a B) := by
    rw [flag_correct d a B hB hM lo]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have H := mul_le_mul_of_nonneg_right (show (B:ℝ) ≤ 2 * ExcessProfile.energy (counts d a) by linarith) hr.le
    nlinarith
  have markpos := lt_of_lt_of_le (by positivity : 0 < 1 / (64*(B:ℝ))) lower
  have success := randomized_source_cap (source d a B) flag (source_mass d a B)
    (1/(64*(B:ℝ))) L (by positivity) lower (flag_upper d a B) (QuantumExcessExecution.naturalIterationCap_valid B hB)
  have coll := collision_probability d a hM hF
  change (1:ℝ)/2 ≤ (∑ v, if 2 ≤ counts d a v then Complex.normSq (profile (counts d a) v) else 0) /
    (∑ v, Complex.normSq (profile (counts d a) v)) at coll
  rw [profile_total] at coll
  have numer := (le_div_iff₀ hp).mp coll
  have per (j : ℕ) : markedMass flag (run (source d a B) flag j) / 2 ≤
      ∑ v, if 2 ≤ counts d a v then Complex.normSq (output d a B j v) else 0 := by
    obtain ⟨c, hc⟩ := output_scale d a B hB hM lo markpos j
    rw [← output_mass, hc, mass]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
    have factor : (∑ v, if 2 ≤ counts d a v then Complex.normSq c * Complex.normSq (profile (counts d a) v) else 0) =
        Complex.normSq c * ∑ v, if 2 ≤ counts d a v then Complex.normSq (profile (counts d a) v) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : 2 ≤ counts d a v <;> simp [h]
    rw [factor, profile_total]
    nlinarith [mul_le_mul_of_nonneg_left numer (Complex.normSq_nonneg c)]
  have sum := Finset.sum_le_sum (s:=Finset.range L) (fun j _ => per j)
  rw [← Finset.sum_div] at sum
  have avg := div_le_div_of_nonneg_right sum (Nat.cast_nonneg L)
  rw [div_right_comm] at avg
  unfold randomizedSuccess at success
  linarith

theorem correct_guess (B : ℕ) (hB : 0 < B) (hM : Fintype.card G ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) (hi : B ≤ 2 * surplus d a) :
    (1:ℝ)/8 ≤ ∑ v, if 2 ≤ counts d a v then weight d a B v else 0 := by
  apply (flagged_correct_guess d a B hB hM lo hi).trans
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro v _
  by_cases hit : 2 ≤ counts d a v
  · simp only [hit,ite_true,weight]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (output_le_one d a B j)
    · exact le_rfl
  · simp [hit]

end
end PESS.FiniteAbelianSampler
