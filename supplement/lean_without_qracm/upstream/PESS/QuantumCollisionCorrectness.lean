module

public import PESS.SearchExecution
public import PESS.QuantumPaddedExecution

@[expose] public section

/-!
# Functional correctness of an executed ideal collision procedure

The program samples a residue using the explicit clipped Fourier source,
randomized reflected-state amplification and inverse Fourier transform.
It then executes two capped witness searches, excluding the first witness
on the second search. All output weights are derived from those actual
executed states. Failed flag measurements and failed exact validations
contribute to the missing mass of the output subprobability distribution.

This completes an ideal semantic pipeline, not the manuscript's efficient
implementation theorem: source preparation and Fourier transforms here
are exact finite-dimensional operations, and witnesses are searched on
the full domain rather than the time-space dictionary construction.
-/

namespace PESS.QuantumCollisionCorrectness

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution SearchExecution

variable {q : ℕ} [NeZero q] {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- The source register is the explicit power-of-two dimension q <= R < 2q. -/
noncomputable def paddedSamplerSource (σ : X → ZMod q) (B : ℕ) :
    State (Fin (QuantumPaddedExecution.sourceDimension q) × Bool) :=
  QuantumPaddedExecution.source (ExcessFourier.excessProfile σ) B

noncomputable def paddedSamplerOutput (σ : X → ZMod q) (B j : ℕ) : ZMod q → ℂ :=
  QuantumPaddedExecution.output (QuantumPaddedExecution.sourceDimension_bounds q).1
    (run (paddedSamplerSource σ B) QuantumPaddedExecution.paddedFlag j)

noncomputable def paddedSamplerCollisionProbability (σ : X → ZMod q) (B : ℕ) : ℝ :=
  QuantumPaddedExecution.randomizedCollision (QuantumPaddedExecution.sourceDimension_bounds q).1
    (isCollision σ) (paddedSamplerSource σ B) (naturalIterationCap B)

/-- Actual residue output weights after the capped, padded Fourier procedure. -/
noncomputable def residueWeight (σ : X → ZMod q) (B : ℕ) (r : ZMod q) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    Complex.normSq (paddedSamplerOutput σ B j r)) / naturalIterationCap B

omit [DecidableEq X] in
omit [Nonempty X] in
theorem residueWeight_nonneg (σ : X → ZMod q) (B : ℕ) (r : ZMod q) :
    0 ≤ residueWeight σ B r := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  · positivity

omit [DecidableEq X] in
omit [Nonempty X] in
theorem residueWeight_sum_le_success (σ : X → ZMod q) (B : ℕ) :
    (∑ r, residueWeight σ B r) ≤
      randomizedSuccess (paddedSamplerSource σ B) QuantumPaddedExecution.paddedFlag
        (naturalIterationCap B) := by
  unfold residueWeight randomizedSuccess
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j hj
  exact QuantumPaddedExecution.output_mass_le_flag _ _

omit [DecidableEq X] in
omit [Nonempty X] in
theorem residueWeight_sum_le_one (σ : X → ZMod q) (B : ℕ) :
    (∑ r, residueWeight σ B r) ≤ 1 := by
  apply (residueWeight_sum_le_success σ B).trans
  apply randomizedSuccess_le_one _ _ (QuantumPaddedExecution.source_mass _ _)
  unfold naturalIterationCap
  positivity

omit [DecidableEq X] in
omit [Nonempty X] in
theorem residueWeight_collision (σ : X → ZMod q) (B : ℕ) :
    (∑ r, if isCollision σ r then residueWeight σ B r else 0) =
      paddedSamplerCollisionProbability σ B := by
  unfold residueWeight paddedSamplerCollisionProbability
    QuantumPaddedExecution.randomizedCollision QuantumPaddedExecution.collisionMass
  have hite (r : ZMod q) :
      (if isCollision σ r = true then
        (∑ j ∈ Finset.range (naturalIterationCap B),
          Complex.normSq (paddedSamplerOutput σ B j r)) /
            naturalIterationCap B else 0) =
      (∑ j ∈ Finset.range (naturalIterationCap B),
        if isCollision σ r = true then
          Complex.normSq (paddedSamplerOutput σ B j r) else 0) /
            naturalIterationCap B := by cases isCollision σ r <;> simp
  simp_rw [hite]
  rw [← Finset.sum_div, Finset.sum_comm]
  rfl

/-- A complete attempt's output distribution on ordered witness pairs. -/
noncomputable def outputPairWeight (σ : X → ZMod q) (B : ℕ) (x y : X) : ℝ :=
  ∑ r, residueWeight σ B r * pairWeight σ r x y

theorem outputPairWeight_nonneg (σ : X → ZMod q) (B : ℕ) (x y : X) :
    0 ≤ outputPairWeight σ B x y := by
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (residueWeight_nonneg _ _ _) (pairWeight_nonneg _ _ _ _)

/-- Every returned pair is distinct and exactly colliding, at every guess. -/
theorem outputPairWeight_valid (σ : X → ZMod q) (B : ℕ) (x y : X)
    (h : outputPairWeight σ B x y ≠ 0) : x ≠ y ∧ σ x = σ y := by
  by_contra hv
  apply h
  apply Finset.sum_eq_zero
  intro r hr
  have hz : pairWeight σ r x y = 0 := by
    by_contra hn
    obtain ⟨hx, hy, hxy⟩ := pairWeight_valid σ r x y hn
    exact hv ⟨hxy, hx.trans hy.symm⟩
  rw [hz, mul_zero]

theorem outputPairWeight_sum (σ : X → ZMod q) (B : ℕ) :
    (∑ x, ∑ y, outputPairWeight σ B x y) =
      ∑ r, residueWeight σ B r * (∑ x, ∑ y, pairWeight σ r x y) := by
  unfold outputPairWeight
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (ZMod q)))]
  simp_rw [Finset.mul_sum]

/-- The complete attempt is a subprobability distribution, including wrong guesses. -/
theorem outputPairWeight_sum_le_one (σ : X → ZMod q) (B : ℕ) :
    (∑ x, ∑ y, outputPairWeight σ B x y) ≤ 1 := by
  rw [outputPairWeight_sum]
  calc
    _ ≤ ∑ r, residueWeight σ B r := by
      apply Finset.sum_le_sum
      intro r hr
      exact (mul_le_mul_of_nonneg_left (pairWeight_sum_le_one σ r)
        (residueWeight_nonneg σ B r)).trans_eq (mul_one _)
    _ ≤ 1 := residueWeight_sum_le_one σ B

omit [NeZero q] [Nonempty X] [DecidableEq X] in
theorem two_witnesses_of_multiplicity (σ : X → ZMod q) (r : ZMod q)
    (h : 2 ≤ ExcessFourier.multiplicity σ r) :
    ∃ a b, a ≠ b ∧ σ a = r ∧ σ b = r := by
  have hc : 1 < (Finset.univ.filter fun x => σ x = r).card := by
    change 2 ≤ (Finset.univ.filter fun x => σ x = r).card at h
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  exact ⟨a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩

/-- The actual complete ideal attempt returns a valid collision with probability
at least 1/128 at a correct dyadic scale. No ideal residue law or witness oracle
is assumed: both have been derived from explicit reflected-state executions.
-/
theorem complete_ideal_collision_attempt (σ : X → ZMod q) (B : ℕ)
    (hqX : q < Fintype.card X) (hB : 0 < B)
    (hFB : ExcessProfile.excess (ExcessFourier.multiplicity σ) ≤ B)
    (hBF : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity σ)) :
    (1 : ℝ) / 128 ≤ ∑ x, ∑ y, outputPairWeight σ B x y := by
  have hsampler : (1 : ℝ) / 8 ≤ paddedSamplerCollisionProbability σ B :=
    (QuantumPaddedExecution.padded_sampler_collision
      (QuantumPaddedExecution.sourceDimension_bounds q).1
      (QuantumPaddedExecution.sourceDimension_bounds q).2.le σ B hqX.le
      (IdealSampler.excess_pos_of_pigeonhole σ hqX) hB hFB hBF).2.2
  rw [← residueWeight_collision] at hsampler
  rw [outputPairWeight_sum]
  have hterm (r : ZMod q) :
      (if isCollision σ r then residueWeight σ B r else 0) / 16 ≤
        residueWeight σ B r * (∑ x, ∑ y, pairWeight σ r x y) := by
    cases hcol : isCollision σ r with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
        apply mul_nonneg (residueWeight_nonneg _ _ _)
        exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => pairWeight_nonneg _ _ _ _))
    | true =>
        have htwo : 2 ≤ ExcessFourier.multiplicity σ r := by
          simpa only [isCollision, decide_eq_true_eq] using hcol
        have hp := pairWeight_success σ r (two_witnesses_of_multiplicity σ r htwo)
        simp only [↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left hp (residueWeight_nonneg σ B r)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hterm r)
  rw [← Finset.sum_div] at hs
  linarith

end PESS.QuantumCollisionCorrectness
