module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Executed finite-vector amplitude amplification

The program in this file actually alternates a predicate phase flip and
the reflection about the prepared source vector.  Its state is not defined
by the desired closed form.  The closed form, Born success probability,
and preservation of the conditional marked law are proved from that run.

This is exact finite-dimensional semantics.  Efficient implementation of
the source preparation, numerical approximation, and gate costs are
separate obligations.  No main PESS running-time theorem is asserted.
-/

namespace PESS.QuantumAmplification

open scoped BigOperators

variable {X : Type*} [Fintype X]

abbrev State (X : Type*) := X → ℂ

noncomputable def overlap (v w : State X) : ℂ :=
  ∑ x, star (v x) * w x

noncomputable def mass (v : State X) : ℝ := ∑ x, Complex.normSq (v x)

noncomputable def markedMass (mark : X → Bool) (v : State X) : ℝ :=
  ∑ x, if mark x then Complex.normSq (v x) else 0

/-- The actual phase oracle for the supplied Boolean predicate. -/
def phaseFlip (mark : X → Bool) (v : State X) : State X :=
  fun x => if mark x then -v x else v x

/-- Reflection about a normalized prepared state. -/
noncomputable def sourceReflect (source v : State X) : State X :=
  fun x => 2 * overlap source v * source x - v x

/-- The executed amplification step, with the oracle first. -/
noncomputable def step (source : State X) (mark : X → Bool) (v : State X) : State X :=
  sourceReflect source (phaseFlip mark v)

/-- The actual iteration is recursive execution, not a trigonometric specification. -/
noncomputable def run (source : State X) (mark : X → Bool) : ℕ → State X
  | 0 => source
  | k + 1 => step source mark (run source mark k)

omit [Fintype X] in
theorem phaseFlip_twice (mark : X → Bool) (v : State X) :
    phaseFlip mark (phaseFlip mark v) = v := by
  funext x
  simp only [phaseFlip]
  split <;> simp

theorem phaseFlip_mass (mark : X → Bool) (v : State X) :
    mass (phaseFlip mark v) = mass v := by
  unfold mass phaseFlip
  apply Finset.sum_congr rfl
  intro x hx
  split <;> simp

theorem overlap_self (v : State X) : overlap v v = (mass v : ℂ) := by
  unfold overlap mass
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  simpa [mul_comm] using Complex.mul_conj (v x)

theorem overlap_add_right (u v w : State X) :
    overlap u (v + w) = overlap u v + overlap u w := by
  simp [overlap, mul_add, Finset.sum_add_distrib]

theorem overlap_smul_right (u v : State X) (c : ℂ) :
    overlap u (c • v) = c * overlap u v := by
  simp only [overlap, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem overlap_add_left (u v w : State X) :
    overlap (u + v) w = overlap u w + overlap v w := by
  simp [overlap, add_mul, Finset.sum_add_distrib]

theorem overlap_smul_left (u v : State X) (c : ℂ) :
    overlap (c • u) v = star c * overlap u v := by
  simp only [overlap, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem overlap_sub_right (u v w : State X) :
    overlap u (v - w) = overlap u v - overlap u w := by
  simp [overlap, mul_sub, Finset.sum_sub_distrib]

theorem overlap_sub_left (u v w : State X) :
    overlap (u - v) w = overlap u w - overlap v w := by
  simp [overlap, sub_mul, Finset.sum_sub_distrib]

theorem overlap_symm (u v : State X) : star (overlap u v) = overlap v u := by
  unfold overlap
  simp only [star_sum, star_mul, star_star]

theorem sourceReflect_eq (source v : State X) :
    sourceReflect source v = (2 * overlap source v) • source - v := rfl

/-- Reflection is genuinely reversible on the whole finite state space. -/
theorem sourceReflect_twice (source v : State X) (hnorm : mass source = 1) :
    sourceReflect source (sourceReflect source v) = v := by
  have hs : overlap source source = 1 := by rw [overlap_self, hnorm]; norm_num
  have hov : overlap source (sourceReflect source v) = overlap source v := by
    rw [sourceReflect_eq, overlap_sub_right, overlap_smul_right, hs]
    ring
  funext x
  change 2 * overlap source (sourceReflect source v) * source x -
    (2 * overlap source v * source x - v x) = v x
  rw [hov]
  ring

/-- Reflection preserves Born mass for every vector, not just the invariant plane. -/
theorem sourceReflect_mass (source v : State X) (hnorm : mass source = 1) :
    mass (sourceReflect source v) = mass v := by
  have hs : overlap source source = 1 := by rw [overlap_self, hnorm]; norm_num
  have h : overlap (sourceReflect source v) (sourceReflect source v) = overlap v v := by
    simp only [sourceReflect_eq, overlap_sub_left, overlap_sub_right,
      overlap_smul_left, overlap_smul_right, hs, star_mul, star_ofNat, overlap_symm]
    ring
  rw [overlap_self, overlap_self] at h
  exact_mod_cast h

/-- A normalized good/bad split, including its actual predicate supports. -/
structure Split (mark : X → Bool) where
  good : State X
  bad : State X
  good_mass : mass good = 1
  bad_mass : mass bad = 1
  good_support : ∀ x, mark x = false → good x = 0
  bad_support : ∀ x, mark x = true → bad x = 0

namespace Split

variable {mark : X → Bool} (s : Split mark)

noncomputable def stateAt (θ : ℝ) : State X :=
  (Real.sin θ : ℂ) • s.good + (Real.cos θ : ℂ) • s.bad

theorem good_bad : overlap s.good s.bad = 0 := by
  unfold overlap
  apply Finset.sum_eq_zero
  intro x hx
  cases h : mark x with
  | false => simp [s.good_support x h]
  | true => simp [s.bad_support x h]

theorem bad_good : overlap s.bad s.good = 0 := by
  unfold overlap
  apply Finset.sum_eq_zero
  intro x hx
  cases h : mark x with
  | false => simp [s.good_support x h]
  | true => simp [s.bad_support x h]

theorem good_good : overlap s.good s.good = 1 := by
  rw [overlap_self, s.good_mass]
  norm_num

theorem bad_bad : overlap s.bad s.bad = 1 := by
  rw [overlap_self, s.bad_mass]
  norm_num

theorem phaseFlip_stateAt (θ : ℝ) :
    phaseFlip mark (s.stateAt θ) =
      (-(Real.sin θ : ℂ)) • s.good + (Real.cos θ : ℂ) • s.bad := by
  funext x
  cases h : mark x with
  | false => simp [phaseFlip, stateAt, h, s.good_support x h]
  | true => simp [phaseFlip, stateAt, h, s.bad_support x h]

theorem overlap_flipped_state (θ φ : ℝ) :
    overlap (s.stateAt θ) (phaseFlip mark (s.stateAt φ)) =
      ((Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ : ℝ) : ℂ) := by
  rw [s.phaseFlip_stateAt]
  simp only [stateAt, overlap_add_left, overlap_add_right,
    overlap_smul_left, overlap_smul_right, s.good_good, s.bad_bad,
    s.good_bad, s.bad_good]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_one, mul_zero,
    zero_add, add_zero, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- One real executed reflection-oracle step rotates by twice the source angle. -/
theorem step_stateAt (θ φ : ℝ) :
    step (s.stateAt θ) mark (s.stateAt φ) = s.stateAt (φ + 2 * θ) := by
  unfold step sourceReflect
  rw [s.overlap_flipped_state]
  rw [s.phaseFlip_stateAt]
  funext x
  simp only [stateAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs : 2 * (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ) *
      Real.sin θ + Real.sin φ = Real.sin (φ + 2 * θ) := by
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    nlinarith [congrArg (fun t : ℝ => t * Real.sin φ) (Real.sin_sq_add_cos_sq θ)]
  have hc : 2 * (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ) *
      Real.cos θ - Real.cos φ = Real.cos (φ + 2 * θ) := by
    rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hsc := congrArg (fun r : ℝ => (r : ℂ)) hs
  have hcc := congrArg (fun r : ℝ => (r : ℂ)) hc
  push_cast at hsc hcc ⊢
  linear_combination (s.good x) * hsc + (s.bad x) * hcc

/-- Closed form derived from the recursive execution. -/
theorem run_stateAt (θ : ℝ) (k : ℕ) :
    run (s.stateAt θ) mark k = s.stateAt (((2 : ℝ) * k + 1) * θ) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
      rw [run, ih, s.step_stateAt]
      congr 1
      push_cast
      ring

theorem markedMass_stateAt (θ : ℝ) :
    markedMass mark (s.stateAt θ) = Real.sin θ ^ 2 := by
  have hm : markedMass mark s.good = mass s.good := by
    unfold markedMass mass
    apply Finset.sum_congr rfl
    intro x hx
    cases h : mark x with
    | false => simp [s.good_support x h]
    | true => simp
  calc
    markedMass mark (s.stateAt θ) =
        Real.sin θ ^ 2 * markedMass mark s.good := by
      unfold markedMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      cases h : mark x with
      | false => simp
      | true =>
          simp only [↓reduceIte, stateAt, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, s.bad_support x h, mul_zero, add_zero,
            Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
    _ = Real.sin θ ^ 2 := by rw [hm, s.good_mass, mul_one]

theorem stateAt_mass (θ : ℝ) : mass (s.stateAt θ) = 1 := by
  have h : overlap (s.stateAt θ) (s.stateAt θ) = 1 := by
    simp only [stateAt, overlap_add_left, overlap_add_right,
      overlap_smul_left, overlap_smul_right, s.good_good, s.bad_bad,
      s.good_bad, s.bad_good, Complex.star_def, Complex.conj_ofReal,
      mul_one, mul_zero, zero_add, add_zero]
    have hs := congrArg (fun r : ℝ => (r : ℂ)) (Real.sin_sq_add_cos_sq θ)
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at hs
    linear_combination hs
  rw [overlap_self] at h
  exact_mod_cast h

/-- Born success probability of the same executed program. -/
theorem run_markedMass (θ : ℝ) (k : ℕ) :
    markedMass mark (run (s.stateAt θ) mark k) =
      Real.sin (((2 : ℝ) * k + 1) * θ) ^ 2 := by
  rw [s.run_stateAt, s.markedMass_stateAt]

/-- Every marked output has the same conditional law after every successful run. -/
theorem run_marked_distribution (θ : ℝ) (k : ℕ) (x : X)
    (hx : mark x = true)
    (hp : markedMass mark (run (s.stateAt θ) mark k) ≠ 0) :
    Complex.normSq (run (s.stateAt θ) mark k x) /
        markedMass mark (run (s.stateAt θ) mark k) =
      Complex.normSq (s.good x) := by
  rw [s.run_stateAt, s.markedMass_stateAt] at hp ⊢
  simp only [stateAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    s.bad_support x hx, mul_zero, add_zero, Complex.normSq_mul,
    Complex.normSq_ofReal]
  simpa only [pow_two] using
    (mul_div_cancel_left₀ (Complex.normSq (s.good x)) hp)

end Split

/-- The actual classical mixture: choose a uniform iteration count below `L`. -/
noncomputable def randomizedSuccess (source : State X) (mark : X → Bool) (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L, markedMass mark (run source mark j)) / L

theorem sine_square_telescoping_term (θ φ : ℝ) :
    4 * Real.sin (2 * θ) * Real.sin φ ^ 2 =
      2 * Real.sin (2 * θ) + Real.sin (2 * φ - 2 * θ) -
        Real.sin (2 * φ + 2 * θ) := by
  simp only [Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  nlinarith [congrArg (fun t : ℝ => t * Real.sin (2 * θ))
    (Real.sin_sq_add_cos_sq φ)]

/-- A division-free telescoping identity, valid even at degenerate angles. -/
theorem randomized_success_sum (θ : ℝ) (L : ℕ) :
    4 * Real.sin (2 * θ) *
      (∑ j ∈ Finset.range L, Real.sin (((2 : ℝ) * j + 1) * θ) ^ 2) =
      2 * L * Real.sin (2 * θ) - Real.sin (4 * L * θ) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h := sine_square_telescoping_term θ (((2 : ℝ) * L + 1) * θ)
      have hleft : 2 * (((2 : ℝ) * L + 1) * θ) - 2 * θ = 4 * L * θ := by ring
      have hright : 2 * (((2 : ℝ) * L + 1) * θ) + 2 * θ = 4 * (L + 1) * θ := by ring
      rw [hleft, hright] at h
      push_cast
      linarith

/-- Uniformly random capped amplification succeeds without knowing the source angle. -/
theorem randomized_success_lower_bound (θ : ℝ) (L : ℕ)
    (hL : 0 < L) (ht : 0 < Real.sin (2 * θ))
    (hcap : 1 ≤ (L : ℝ) * Real.sin (2 * θ)) :
    (1 : ℝ) / 4 ≤
      (∑ j ∈ Finset.range L, Real.sin (((2 : ℝ) * j + 1) * θ) ^ 2) / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  apply (le_div_iff₀ hLr).2
  have hsum := randomized_success_sum θ L
  have hsin := Real.sin_le_one (4 * L * θ)
  nlinarith

theorem randomized_run_lower_bound {mark : X → Bool} (s : Split mark)
    (θ : ℝ) (L : ℕ) (hL : 0 < L) (ht : 0 < Real.sin (2 * θ))
    (hcap : 1 ≤ (L : ℝ) * Real.sin (2 * θ)) :
    (1 : ℝ) / 4 ≤ randomizedSuccess (s.stateAt θ) mark L := by
  unfold randomizedSuccess
  simp_rw [s.run_markedMass]
  exact randomized_success_lower_bound θ L hL ht hcap

/-- The lower bound supplied to the algorithm is enough to choose a cap.
Only the source analysis mentions `θ`; the cap uses the supplied `p₀`.
-/
theorem sin_double_ge_of_success_lower (θ p₀ : ℝ)
    (hp₀ : 0 < p₀) (hs : 0 ≤ Real.sin θ) (hc : 0 ≤ Real.cos θ)
    (hlower : p₀ ≤ Real.sin θ ^ 2)
    (hupper : Real.sin θ ^ 2 ≤ 1 / 4) :
    Real.sqrt (3 * p₀) ≤ Real.sin (2 * θ) := by
  have ht : 0 ≤ Real.sin (2 * θ) := by rw [Real.sin_two_mul]; positivity
  have hsqrt : Real.sqrt (3 * p₀) ^ 2 = 3 * p₀ :=
    Real.sq_sqrt (by positivity)
  have hsq : 3 * p₀ ≤ Real.sin (2 * θ) ^ 2 := by
    rw [Real.sin_two_mul]
    have hid := Real.sin_sq_add_cos_sq θ
    have hprod := mul_nonneg (sq_nonneg (Real.sin θ)) (sub_nonneg.mpr hupper)
    nlinarith [congrArg (fun t : ℝ => t * Real.sin θ ^ 2) hid]
  nlinarith [Real.sqrt_nonneg (3 * p₀)]

/-- Concrete unknown-success cap theorem for the actual iterated reflections. -/
theorem randomized_run_cap {mark : X → Bool} (s : Split mark)
    (θ p₀ : ℝ) (L : ℕ) (hp₀ : 0 < p₀)
    (hs : 0 ≤ Real.sin θ) (hc : 0 ≤ Real.cos θ)
    (hlower : p₀ ≤ Real.sin θ ^ 2)
    (hupper : Real.sin θ ^ 2 ≤ 1 / 4)
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * p₀)) :
    (1 : ℝ) / 4 ≤ randomizedSuccess (s.stateAt θ) mark L := by
  have hroot := Real.sqrt_pos.2 (by positivity : 0 < 3 * p₀)
  have htrig := sin_double_ge_of_success_lower θ p₀ hp₀ hs hc hlower hupper
  have hL : 0 < L := by
    by_contra h
    have : L = 0 := by omega
    norm_num [this] at hcap
  apply randomized_run_lower_bound s θ L hL (lt_of_lt_of_le hroot htrig)
  exact hcap.trans (mul_le_mul_of_nonneg_left htrig (Nat.cast_nonneg L))

theorem markedMass_nonneg (mark : X → Bool) (v : State X) :
    0 ≤ markedMass mark v := by
  apply Finset.sum_nonneg
  intro x hx
  split
  · exact Complex.normSq_nonneg _
  · rfl

theorem unmarked_mass (mark : X → Bool) (v : State X) :
    (∑ x, if mark x then (0 : ℝ) else Complex.normSq (v x)) =
      mass v - markedMass mark v := by
  unfold mass markedMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  cases mark x <;> simp

/-- The normalized actual marked projection; no source decomposition is supplied. -/
noncomputable def goodPart (source : State X) (mark : X → Bool) : State X :=
  fun x => if mark x then source x / (Real.sqrt (markedMass mark source) : ℂ) else 0

/-- The normalized actual unmarked projection. -/
noncomputable def badPart (source : State X) (mark : X → Bool) : State X :=
  fun x => if mark x then 0 else source x / (Real.sqrt (1 - markedMass mark source) : ℂ)

theorem goodPart_mass (source : State X) (mark : X → Bool)
    (hp : 0 < markedMass mark source) : mass (goodPart source mark) = 1 := by
  have hsqrt : Complex.normSq (Real.sqrt (markedMass mark source) : ℂ) =
      markedMass mark source := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hp.le]
  calc
    mass (goodPart source mark) = markedMass mark source / markedMass mark source := by
      unfold mass goodPart
      change (∑ x, Complex.normSq (if mark x then source x /
        (Real.sqrt (markedMass mark source) : ℂ) else 0)) =
        (∑ x, if mark x then Complex.normSq (source x) else 0) / markedMass mark source
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      cases h : mark x with
      | false => simp
      | true => simp only [↓reduceIte, Complex.normSq_div, hsqrt]
    _ = 1 := div_self (ne_of_gt hp)

theorem badPart_mass (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (hp : markedMass mark source < 1) :
    mass (badPart source mark) = 1 := by
  have hsqrt : Complex.normSq (Real.sqrt (1 - markedMass mark source) : ℂ) =
      1 - markedMass mark source := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith)]
  calc
    mass (badPart source mark) =
        (∑ x, if mark x then (0 : ℝ) else Complex.normSq (source x)) /
          (1 - markedMass mark source) := by
      unfold mass badPart
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      cases h : mark x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Complex.normSq_div, hsqrt]
      | true => simp
    _ = 1 := by rw [unmarked_mass, hnorm]; exact div_self (by linarith)

/-- The good/bad split is constructed from an actual normalized source. -/
noncomputable def sourceSplit (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (hp0 : 0 < markedMass mark source)
    (hp1 : markedMass mark source < 1) : Split mark where
  good := goodPart source mark
  bad := badPart source mark
  good_mass := goodPart_mass source mark hp0
  bad_mass := badPart_mass source mark hnorm hp1
  good_support := by intro x hx; simp [goodPart, hx]
  bad_support := by intro x hx; simp [badPart, hx]

noncomputable def sourceAngle (source : State X) (mark : X → Bool) : ℝ :=
  Real.arcsin (Real.sqrt (markedMass mark source))

theorem sin_sourceAngle (source : State X) (mark : X → Bool)
    (hp1 : markedMass mark source ≤ 1) :
    Real.sin (sourceAngle source mark) = Real.sqrt (markedMass mark source) := by
  apply Real.sin_arcsin
  · linarith [Real.sqrt_nonneg (markedMass mark source)]
  · exact (Real.sqrt_le_one).2 hp1

theorem cos_sourceAngle (source : State X) (mark : X → Bool) :
    Real.cos (sourceAngle source mark) = Real.sqrt (1 - markedMass mark source) := by
  rw [sourceAngle, Real.cos_arcsin, Real.sq_sqrt (markedMass_nonneg mark source)]

/-- The source's derived split and angle reconstruct exactly that source. -/
theorem sourceSplit_stateAt (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (hp0 : 0 < markedMass mark source)
    (hp1 : markedMass mark source < 1) :
    (sourceSplit source mark hnorm hp0 hp1).stateAt (sourceAngle source mark) = source := by
  funext x
  simp only [Split.stateAt, sourceSplit, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sin_sourceAngle source mark hp1.le, cos_sourceAngle, goodPart, badPart]
  have hgood : (Real.sqrt (markedMass mark source) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr hp0)
  have hbad : (Real.sqrt (1 - markedMass mark source) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by linarith : 0 < 1 - markedMass mark source))
  cases mark x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add] <;>
    field_simp [hgood, hbad]

/-- End point for this primitive: actual source, actual recursive reflections,
actual Born probability, and a cap based only on the supplied success lower bound.
There is no caller-supplied angle, invariant plane, or amplified output state.
-/
theorem randomized_source_cap (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (p₀ : ℝ) (L : ℕ)
    (hp₀ : 0 < p₀) (hlower : p₀ ≤ markedMass mark source)
    (hupper : markedMass mark source ≤ 1 / 4)
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * p₀)) :
    (1 : ℝ) / 4 ≤ randomizedSuccess source mark L := by
  have hp0 : 0 < markedMass mark source := hp₀.trans_le hlower
  have hp1 : markedMass mark source < 1 := by linarith
  let s := sourceSplit source mark hnorm hp0 hp1
  let θ := sourceAngle source mark
  have hs : Real.sin θ = Real.sqrt (markedMass mark source) :=
    sin_sourceAngle source mark hp1.le
  have hc : 0 ≤ Real.cos θ := by
    rw [show θ = sourceAngle source mark from rfl, cos_sourceAngle]
    exact Real.sqrt_nonneg _
  have hsq : Real.sin θ ^ 2 = markedMass mark source := by
    rw [hs, Real.sq_sqrt hp0.le]
  have h := randomized_run_cap s θ p₀ L hp₀ (by rw [hs]; positivity) hc
    (by rwa [hsq]) (by rwa [hsq]) hcap
  rw [show s.stateAt θ = source from sourceSplit_stateAt source mark hnorm hp0 hp1] at h
  exact h

/-- Exact amplitudes at all marked positions in the actual source execution. -/
theorem run_marked_amplitude (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (hp0 : 0 < markedMass mark source)
    (hp1 : markedMass mark source < 1) (k : ℕ) (x : X) (hx : mark x = true) :
    run source mark k x =
      ((Real.sin (((2 : ℝ) * k + 1) * sourceAngle source mark) /
          Real.sqrt (markedMass mark source) : ℝ) : ℂ) * source x := by
  let s := sourceSplit source mark hnorm hp0 hp1
  have hrun := s.run_stateAt (sourceAngle source mark) k
  rw [show s.stateAt (sourceAngle source mark) = source from
    sourceSplit_stateAt source mark hnorm hp0 hp1] at hrun
  rw [hrun]
  simp only [Split.stateAt, s, sourceSplit, goodPart, badPart, hx,
    ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
  push_cast
  ring

/-- All iterated output states remain normalized. -/
theorem run_mass (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (hp0 : 0 < markedMass mark source)
    (hp1 : markedMass mark source < 1) (k : ℕ) : mass (run source mark k) = 1 := by
  let s := sourceSplit source mark hnorm hp0 hp1
  have hrun := s.run_stateAt (sourceAngle source mark) k
  rw [show s.stateAt (sourceAngle source mark) = source from
    sourceSplit_stateAt source mark hnorm hp0 hp1] at hrun
  rw [hrun, s.stateAt_mass]

/-- Normalization also holds for zero or certain initial success. -/
theorem run_mass_normalized (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (k : ℕ) : mass (run source mark k) = 1 := by
  induction k with
  | zero => exact hnorm
  | succ k ih =>
      rw [run, step, sourceReflect_mass _ _ hnorm, phaseFlip_mass, ih]

theorem markedMass_le_mass (mark : X → Bool) (v : State X) :
    markedMass mark v ≤ mass v := by
  apply Finset.sum_le_sum
  intro x hx
  split
  · rfl
  · exact Complex.normSq_nonneg _

theorem randomizedSuccess_le_one (source : State X) (mark : X → Bool)
    (hnorm : mass source = 1) (L : ℕ) (hL : 0 < L) :
    randomizedSuccess source mark L ≤ 1 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  unfold randomizedSuccess
  apply (div_le_iff₀ hLr).2
  have hterm (k : ℕ) : markedMass mark (run source mark k) ≤ 1 := by
    exact (markedMass_le_mass _ _).trans_eq (run_mass_normalized source mark hnorm k)
  have h := Finset.sum_le_sum (s := Finset.range L) (fun k _ => hterm k)
  simpa using h

end PESS.QuantumAmplification
