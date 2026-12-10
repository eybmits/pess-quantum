import Analysis.FiniteAbelianNumericSource
import Analysis.FiniteAbelianMeasurement
import PESS.DenseBin

/-! The finite-arithmetic source and coordinatewise phase measurements run
on the same amplified state. The flag is measured; an unset flag returns
the group identity. The error budget covers all capped rounds. -/
namespace PESS.FiniteAbelianMeasuredSampler
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumExcessExecution
open FiniteAbelianCoefficients FiniteAbelianSampler
noncomputable section
open Classical

variable {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

def dimension := QuantumPaddedExecution.sourceDimension (256*(k+1)*(∏ i, q i)^2)

private instance : NeZero (dimension q) := QuantumPaddedExecution.sourceDimension_neZero _

private theorem dim_bound (i : Fin k) : (q i:ℝ)^2 / dimension q ≤ 1/(256*(k+1:ℝ)) := by
  let Q := ∏ i, q i
  have pos : 0 < Q := Finset.prod_pos (fun i _ => NeZero.pos (q i))
  have : NeZero (256*(k+1)*Q^2) := ⟨by positivity⟩
  have h := (QuantumPaddedExecution.sourceDimension_bounds (256*(k+1)*Q^2)).1
  have le : q i ≤ Q := Nat.le_of_dvd pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hd : (0:ℝ) < dimension q := Nat.cast_pos.mpr (NeZero.pos _)
  apply (div_le_div_iff₀ hd (by positivity)).2
  rw [one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left (256*(k+1)) (Nat.pow_le_pow_left le 2)).trans h

private def slice {G : Type*} [AddCommGroup G] (v : State (Dual G × Bool)) : State (Dual G) := fun χ => v (χ,true)

private theorem slice_mass {G : Type*} [AddCommGroup G] [Fintype G] (v : State (Dual G × Bool)) :
    mass (slice v) = markedMass FiniteAbelianSampler.flag v := by
  simp [mass,markedMass,FiniteAbelianSampler.flag,slice,Fintype.sum_prod_type]

private theorem inverse_slice_error {G : Type*} [AddCommGroup G] [Fintype G]
    (u v : State (Dual G × Bool)) : ‖vector (inverse (slice u) - inverse (slice v))‖ ≤ ‖vector (u-v)‖ := by
  have lin : inverse (slice u) - inverse (slice v) = inverse (slice (u-v)) := by
    funext x; simp [slice,inverse,mul_sub,Finset.sum_sub_distrib,sub_div]
  rw [lin]
  have low := (slice_mass (u-v)).trans_le (markedMass_le_mass _ _)
  have he := inverse_mass (slice (u-v))
  nlinarith [vector_norm_sq (inverse (slice (u-v))), vector_norm_sq (u-v),norm_nonneg (vector (u-v))]

def workState (B j : ℕ) := slice (FiniteAbelianNumericSource.amplified q d a B j)

def outputWeight (B j : ℕ) (x : Group q) : ℝ :=
  (∑ y : Fin k → ZMod (dimension q), if FiniteAbelianMeasurement.decoded q y = x then
     mass (FiniteAbelianMeasurement.runRegisters q y (List.finRange k) (workState q d a B j)) else 0) +
    if x=0 then 1 - mass (workState q d a B j) else 0

private theorem work_le_one (B j : ℕ) : mass (workState q d a B j) ≤ 1 := by
  rw [workState,slice_mass]
  exact (markedMass_le_mass _ _).trans_eq (FiniteAbelianNumericSource.amplified_mass q d a B j)

private theorem total_nonneg {X : Type*} [Fintype X] (z : State X) : 0 ≤ mass z :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem weight_nonnegative (B j : ℕ) (x : Group q) : 0 ≤ outputWeight q d a B j x := by
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro y _; split
    · exact total_nonneg _
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr (work_le_one q d a B j)
    · exact le_rfl

theorem weight_normalized (B j : ℕ) : ∑ x, outputWeight q d a B j x = 1 := by
  simp only [outputWeight,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [FiniteAbelianMeasurement.normalized]

def sampler (B : ℕ) : DenseBin.Law (Group q) where
  weight x := (∑ j ∈ Finset.range (naturalIterationCap B), outputWeight q d a B j x) / naturalIterationCap B
  weight_nonneg x := div_nonneg (Finset.sum_nonneg fun j _ => weight_nonnegative q d a B j x) (Nat.cast_nonneg _)
  weight_sum := by
    have hn : (naturalIterationCap B : ℝ) ≠ 0 := by unfold naturalIterationCap; positivity
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [weight_normalized,hn]

private theorem retention (B j : ℕ) (f : Group q → Bool) :
    (255/256:ℝ) * markedMass f (inverse (workState q d a B j)) ≤
    ∑ x, if f x then outputWeight q d a B j x else 0 := by
  let z := workState q d a B j
  let err : ℝ := 1/(256*((k:ℝ)+1))
  have he : err ≤ 1 := by
    dsimp [err]; apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have scaled := FiniteAbelianMeasurement.decoded_lower q err he (dim_bound q) f z
  have g : (255/256:ℝ) ≤ 1-k*err := by
    dsimp [err]; field_simp; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  apply ((mul_le_mul_of_nonneg_right g (markedMass_nonneg f _)).trans scaled).trans
  let massY (y : Fin k → ZMod (dimension q)) :=
    mass (FiniteAbelianMeasurement.runRegisters q y (List.finRange k) z)
  have swap : (∑ y, if f (FiniteAbelianMeasurement.decoded q y) then massY y else 0) =
      ∑ x, if f x then (∑ y, if FiniteAbelianMeasurement.decoded q y=x then massY y else 0) else 0 := by
    have h (x : Group q) : (if f x then (∑ y, if FiniteAbelianMeasurement.decoded q y=x then massY y else 0) else 0) =
        ∑ y, if FiniteAbelianMeasurement.decoded q y=x then (if f x then massY y else 0) else 0 := by
      cases f x <;> simp
    simp_rw [h]
    rw [Finset.sum_comm]
    simp
  rw [← show (∑ y, if f (FiniteAbelianMeasurement.decoded q y) then massY y else 0) = _ from rfl,swap]
  apply Finset.sum_le_sum
  intro x _
  cases hf : f x
  · simp
  · simp only [ite_true,outputWeight]
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (work_le_one q d a B j)
    · exact le_rfl

/-- At the right surplus scale the measured implementation reaches the
manuscript probability after rounding and all coordinate phase estimates. -/
theorem correct_guess (B : ℕ) (hB : 0 < B) (hd : ∀ i, 0 < d i)
    (hM : Fintype.card (Group q) ≤ ∏ i, d i) (lo : surplus d a ≤ B) (hi : B ≤ 2*surplus d a) :
    (1:ℝ)/10 ≤ ∑ v, if 2 ≤ counts d a v then (sampler q d a B).weight v else 0 := by
  let L := naturalIterationCap B
  let f (v : Group q) : Bool := decide (2 ≤ counts d a v)
  have H : 1/8 ≤ (∑ j ∈ Finset.range L, markedMass f (output d a B j)) / L := by
    simpa [f,markedMass,L] using flagged_correct_guess d a B hB hM lo hi
  have hpos : (0:ℝ)<L := by dsimp [L,naturalIterationCap]; positivity
  have step (j : ℕ) (hj : j ∈ Finset.range L) : (255/256:ℝ)*(markedMass f (output d a B j)-1/256) ≤
      ∑ x, if f x then outputWeight q d a B j x else 0 := by
    let u := FiniteAbelianNumericSource.amplified q d a B j
    let v := run (source d a B) FiniteAbelianSampler.flag j
    have hu : mass (inverse (slice u)) ≤ 1 := by rw [inverse_mass]; exact work_le_one q d a B j
    have hv : mass (inverse (slice v)) ≤ 1 := by
      rw [inverse_mass,slice_mass]
      exact (markedMass_le_mass _ _).trans_eq (run_mass_normalized _ _ (source_mass d a B) j)
    have E := (markedMass_error f _ _ hu hv).trans ((mul_le_mul_of_nonneg_left
      (inverse_slice_error u v) (by norm_num : (0:ℝ)≤2)).trans (FiniteAbelianNumericSource.amplified_error
        q d a B j (Finset.mem_range.mp hj) hB hd hM lo))
    have low := (abs_le.mp E).1
    apply (mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 255/256)).trans (retention q d a B j f)
    change markedMass f (inverse (slice v)) - _ ≤ markedMass f (inverse (slice u))
    linarith
  have sum := Finset.sum_le_sum (s:=Finset.range L) step
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at sum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  have rearrange : (∑ x, if 2 ≤ counts d a x then (sampler q d a B).weight x else 0) =
      (∑ j ∈ Finset.range L, ∑ x, if f x then outputWeight q d a B j x else 0)/L := by
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : 2 ≤ counts d a x <;> simp [h,f,sampler,L]
  rw [rearrange]
  apply (le_div_iff₀ hpos).2
  have hi' := (le_div_iff₀ hpos).mp H
  linarith

end
end PESS.FiniteAbelianMeasuredSampler
