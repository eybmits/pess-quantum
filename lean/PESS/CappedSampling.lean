import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# An actual capped rejection sampler

The sampler below uses the `PMF` monad: each rejected draw is followed by
an independent recursive draw from the same source distribution. Exhausting
the supplied natural-number budget returns `none`. Its laws are derived
from this recursion, not stored as assumptions in an algorithm interface.

This module counts draw attempts. It does not implement or bound the cost
of source generation, an acceptance test, arithmetic, primality testing,
quantum gates, or coherent memory operations.
-/

namespace PESS.CappedSampling

open scoped ENNReal

noncomputable section

variable {α : Type*} [Fintype α]

/-- Total probability mass rejected by one source draw. -/
def failureMass (p : PMF α) (accept : α → Prop) [DecidablePred accept] : ℝ≥0∞ :=
  ∑ a, if accept a then 0 else p a

/-- First accepted sample, or failure after the stated cap. -/
def sample (p : PMF α) (accept : α → Prop) [DecidablePred accept] :
    ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | r + 1 => p.bind fun a =>
      if accept a then PMF.pure (some a) else sample p accept r

/-- Exact recurrence for the failure probability of the actual sampler. -/
theorem sample_none_succ (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) :
    sample p accept (r + 1) none = failureMass p accept * sample p accept r none := by
  classical
  simp only [sample, PMF.bind_apply, tsum_fintype, failureMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : accept a <;> simp [h]

/-- Exhausting `r` independent attempts has probability `q^r`, where `q`
is the single-attempt rejection mass. This includes the zero-attempt case. -/
theorem sample_failure_probability (p : PMF α) (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) :
    sample p accept r none = failureMass p accept ^ r := by
  induction r with
  | zero => simp [sample]
  | succ r ih => rw [sample_none_succ, ih, pow_succ']

/-- Exact accepted-output recurrence, including zero mass at rejected values. -/
theorem sample_some_succ (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) (x : α) :
    sample p accept (r + 1) (some x) =
      (if accept x then p x else 0) +
        failureMass p accept * sample p accept r (some x) := by
  classical
  have hpoint : ∀ a,
      p a * (if accept a then PMF.pure (some a) else sample p accept r) (some x) =
        (if a = x then (if accept x then p x else 0) else 0) +
          (if accept a then 0 else p a) * sample p accept r (some x) := by
    intro a
    by_cases heq : a = x
    · subst a
      by_cases hx : accept x <;> simp [hx]
    · by_cases ha : accept a <;> simp [ha, heq, Ne.symm heq]
  simp only [sample, PMF.bind_apply, tsum_fintype, hpoint,
    Finset.sum_add_distrib, ← Finset.sum_mul, failureMass]
  simp

/-- Every accepted value retains its source weight, multiplied by the same
finite geometric factor, independently of which value was accepted. -/
theorem sample_accepted_mass (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) (x : α) (hx : accept x) :
    sample p accept r (some x) = p x * ∑ j ∈ Finset.range r, failureMass p accept ^ j := by
  induction r with
  | zero => simp [sample]
  | succ r ih =>
      rw [sample_some_succ, if_pos hx, ih, geom_sum_succ]
      ring

/-- A rejected value is never returned, for any cap. -/
theorem sample_rejected_mass (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) (x : α) (hx : ¬ accept x) :
    sample p accept r (some x) = 0 := by
  induction r with
  | zero => simp [sample]
  | succ r ih => simp [sample_some_succ, hx, ih]

/-- Equal source masses on accepted values remain equal after truncation. -/
theorem equal_accepted_masses (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) (x y : α) (hx : accept x) (hy : accept y) (hxy : p x = p y) :
    sample p accept r (some x) = sample p accept r (some y) := by
  rw [sample_accepted_mass p accept r x hx, sample_accepted_mass p accept r y hy, hxy]

/-- Total source mass satisfying the acceptance predicate. -/
def acceptanceMass (p : PMF α) (accept : α → Prop) [DecidablePred accept] : ℝ≥0∞ :=
  ∑ a, if accept a then p a else 0

/-- One-draw rejection mass is a genuine probability, at most one. -/
theorem failureMass_le_one (p : PMF α) (accept : α → Prop) [DecidablePred accept] :
    failureMass p accept ≤ 1 := by
  calc
    failureMass p accept ≤ ∑ a, p a := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases h : accept a <;> simp [h]
    _ = 1 := by rw [← tsum_fintype]; exact p.tsum_coe

/-- A positive cap makes the common geometric factor nonzero and finite. -/
theorem geometric_factor_nonzero_finite (p : PMF α) (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) (hr : 0 < r) :
    (∑ j ∈ Finset.range r, failureMass p accept ^ j) ≠ 0 ∧
      (∑ j ∈ Finset.range r, failureMass p accept ^ j) ≠ ∞ := by
  have hOne : (1 : ℝ≥0∞) ≤ ∑ j ∈ Finset.range r, failureMass p accept ^ j := by
    calc
      1 = failureMass p accept ^ 0 := (pow_zero _).symm
      _ ≤ _ := Finset.single_le_sum (fun j hj => zero_le _) (Finset.mem_range.mpr hr)
  have hFinite : failureMass p accept ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (failureMass_le_one p accept) ENNReal.one_lt_top)
  exact ⟨ne_of_gt (lt_of_lt_of_le zero_lt_one hOne),
    ENNReal.sum_ne_top.mpr (fun j hj => ENNReal.pow_ne_top hFinite)⟩

/-- The total non-failure mass is the source acceptance mass times the same
geometric factor as each individual accepted output. -/
theorem sample_success_mass (p : PMF α) (accept : α → Prop) [DecidablePred accept]
    (r : ℕ) :
    (∑ x, sample p accept r (some x)) =
      acceptanceMass p accept * ∑ j ∈ Finset.range r, failureMass p accept ^ j := by
  rw [acceptanceMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : accept x
  · simp only [if_pos h, sample_accepted_mass p accept r x h]
  · simp only [if_neg h, sample_rejected_mass p accept r x h, zero_mul]

/-- For a positive cap and nonzero source acceptance mass, conditioning the
sampler on success gives exactly the source mass conditioned on acceptance.
The conclusion also proves that the conditioning denominator is nonzero. -/
theorem sample_conditional_mass (p : PMF α) (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) (hr : 0 < r)
    (hAccept : acceptanceMass p accept ≠ 0) (x : α) (hx : accept x) :
    (∑ y, sample p accept r (some y)) ≠ 0 ∧
      sample p accept r (some x) / (∑ y, sample p accept r (some y)) =
        p x / acceptanceMass p accept := by
  obtain ⟨hGeomZero, hGeomTop⟩ := geometric_factor_nonzero_finite p accept r hr
  constructor
  · rw [sample_success_mass]
    exact mul_ne_zero hAccept hGeomZero
  · rw [sample_accepted_mass p accept r x hx, sample_success_mass]
    exact ENNReal.mul_div_mul_right _ _ hGeomZero hGeomTop

/-- In particular, any two accepted outputs of a uniform finite source have
identical conditional mass after a positive number of capped attempts. -/
theorem uniform_conditional_masses [Nonempty α] (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) (hr : 0 < r)
    (hAccept : acceptanceMass (PMF.uniformOfFintype α) accept ≠ 0)
    (x y : α) (hx : accept x) (hy : accept y) :
    (∑ a, sample (PMF.uniformOfFintype α) accept r (some a)) ≠ 0 ∧
      sample (PMF.uniformOfFintype α) accept r (some x) /
        (∑ a, sample (PMF.uniformOfFintype α) accept r (some a)) =
      sample (PMF.uniformOfFintype α) accept r (some y) /
        (∑ a, sample (PMF.uniformOfFintype α) accept r (some a)) := by
  obtain ⟨hDenom, hX⟩ := sample_conditional_mass
    (PMF.uniformOfFintype α) accept r hr hAccept x hx
  obtain ⟨_, hY⟩ := sample_conditional_mass
    (PMF.uniformOfFintype α) accept r hr hAccept y hy
  refine ⟨hDenom, ?_⟩
  rw [hX, hY, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-- The same sampler with an explicit counter incremented on every source
draw, including the final accepted draw or final rejected draw. -/
def countedSample (p : PMF α) (accept : α → Prop) [DecidablePred accept] :
    ℕ → PMF (ℕ × Option α)
  | 0 => PMF.pure (0, none)
  | r + 1 => p.bind fun a =>
      if accept a then PMF.pure (1, some a)
      else (countedSample p accept r).map (fun z => (z.1 + 1, z.2))

omit [Fintype α] in
/-- Forgetting the actual attempt counter recovers the original sampler.
Thus the clock theorem below applies to the same distribution whose failure
and accepted-mass laws were proved above. -/
theorem countedSample_projection (p : PMF α) (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) :
    (countedSample p accept r).map Prod.snd = sample p accept r := by
  induction r with
  | zero => simp [countedSample, sample, PMF.pure_map]
  | succ r ih =>
      rw [countedSample, sample, PMF.map_bind]
      apply congrArg (PMF.bind p)
      funext a
      by_cases ha : accept a
      · simp [ha, PMF.pure_map]
      · simp only [if_neg ha, PMF.map_comp]
        exact ih

omit [Fintype α] in
/-- Every outcome in the actual counted sampler's support uses at most the
supplied number of draws. This bound has no acceptance-probability premise. -/
theorem countedSample_clock (p : PMF α) (accept : α → Prop)
    [DecidablePred accept] (r : ℕ) :
    ∀ z ∈ (countedSample p accept r).support, z.1 ≤ r := by
  induction r with
  | zero =>
      intro z hz
      have hz' : z = (0, none) := by
        simpa only [countedSample, PMF.mem_support_pure_iff] using hz
      subst z
      exact Nat.le_refl 0
  | succ r ih =>
      intro z hz
      rw [countedSample, PMF.mem_support_bind_iff] at hz
      obtain ⟨a, ha, hz⟩ := hz
      by_cases hAccept : accept a
      · simp only [if_pos hAccept, PMF.mem_support_pure_iff] at hz
        subst z
        exact Nat.succ_le_succ (Nat.zero_le r)
      · simp only [if_neg hAccept, PMF.mem_support_map_iff] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact Nat.succ_le_succ (ih y hy)


end

end PESS.CappedSampling
