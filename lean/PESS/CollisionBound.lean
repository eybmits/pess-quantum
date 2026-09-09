import PESS.Overlap
import PESS.MomentBounds

/-!
# Connecting finite collision counts to the repeated-fiber moment estimate

The main theorem refers to concrete finite collision events inside an arbitrary
ambient population.  Its first and second moments are derived from actual
finite sums; no moment formula, independence, or probability estimate is assumed.
The file makes no assertion about quantum-walk implementation or runtime.
-/

open scoped BigOperators

namespace PESS

section ConcreteMomentBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Normalized number of samples containing `j` prescribed positions. -/
noncomputable def containmentRatio (B r j : ℕ) : ℝ :=
  ((if j ≤ r then (B - j).choose (r - j) else 0 : ℕ) : ℝ) / (B.choose r : ℝ)

theorem containmentRatio_two (B r : ℕ) (hr : r ≤ B) (hB : 2 ≤ B) :
    containmentRatio B r 2 = MomentBounds.inclusion2 B r := by
  rw [containmentRatio, containment_probability_eq_descFactorial B r 2 hr hB,
    cast_descFactorial_two, cast_descFactorial_two,
    MomentBounds.inclusion2_as_falling_ratio]

theorem containmentRatio_three (B r : ℕ) (hr : r ≤ B) (hB : 3 ≤ B) :
    containmentRatio B r 3 = MomentBounds.inclusion3 B r := by
  rw [containmentRatio, containment_probability_eq_descFactorial B r 3 hr hB,
    cast_descFactorial_three, cast_descFactorial_three,
    MomentBounds.inclusion3_as_falling_ratio]

theorem containmentRatio_four (B r : ℕ) (hr : r ≤ B) (hB : 4 ≤ B) :
    containmentRatio B r 4 = MomentBounds.inclusion4 B r := by
  rw [containmentRatio, containment_probability_eq_descFactorial B r 4 hr hB,
    cast_descFactorial_four, cast_descFactorial_four,
    MomentBounds.inclusion4_as_falling_ratio]

/-- The actual normalized second moment of sampling equal fibers is bounded
by `μ(1 + 2 h r/B) + μ²`, for every legal sample size. -/
theorem embedded_fiberPair_second_moment_bound
    (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (hU : ∀ e : FiberPair K h, (fiberPairPositions e).image embedding ⊆ U)
    (hB : 4 ≤ U.card) (hr : 2 ≤ r) (hrB : r ≤ U.card) :
    let E := fixedSizeCollisionEvents U
      (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r
    let μ := ((∑ S, eventMultiplicity E S : ℕ) : ℝ) / (U.card.choose r : ℝ)
    let m2 := ((∑ S, (eventMultiplicity E S) ^ 2 : ℕ) : ℝ) /
      (U.card.choose r : ℝ)
    m2 ≤ μ * (1 + 2 * (h : ℝ) * ((r : ℝ) / (U.card : ℝ))) + μ ^ 2 := by
  classical
  dsimp only
  let E := fixedSizeCollisionEvents U
    (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r
  let μ : ℝ := ((∑ S, eventMultiplicity E S : ℕ) : ℝ) / (U.card.choose r : ℝ)
  let m2 : ℝ := ((∑ S, (eventMultiplicity E S) ^ 2 : ℕ) : ℝ) /
    (U.card.choose r : ℝ)
  let Q : ℕ := K * h.choose 2
  let D : ℕ := K * h * (h - 1) * (h - 2)
  let L : ℕ := Q ^ 2 - Q - D
  let p2 := containmentRatio U.card r 2
  let p3 := containmentRatio U.card r 3
  let p4 := containmentRatio U.card r 4
  let q : ℝ := (r : ℝ) / (U.card : ℝ)
  change m2 ≤ μ * (1 + 2 * (h : ℝ) * q) + μ ^ 2
  have hBreal : (4 : ℝ) ≤ U.card := by exact_mod_cast hB
  have hrreal : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrBreal : (r : ℝ) ≤ U.card := by exact_mod_cast hrB
  have hp2eq : p2 = MomentBounds.inclusion2 U.card r :=
    containmentRatio_two U.card r hrB (by omega)
  have hp3eq : p3 = MomentBounds.inclusion3 U.card r :=
    containmentRatio_three U.card r hrB (by omega)
  have hp4eq : p4 = MomentBounds.inclusion4 U.card r :=
    containmentRatio_four U.card r hrB hB
  have hp2 : 0 ≤ p2 := by
    rw [hp2eq]
    exact MomentBounds.inclusion2_nonneg _ _ hBreal hrreal
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp3 : p3 ≤ q * p2 := by
    rw [hp3eq, hp2eq]
    exact MomentBounds.inclusion3_le_scaled_inclusion2 _ _ hBreal hrreal hrBreal
  have hp4 : p4 ≤ p2 ^ 2 := by
    rw [hp4eq, hp2eq]
    by_cases hr3 : 3 ≤ r
    · exact MomentBounds.inclusion4_le_inclusion2_sq _ _ hBreal
        (by exact_mod_cast hr3) hrBreal
    · have hr2 : r = 2 := by omega
      rw [hr2]
      exact MomentBounds.inclusion4_at_two_le_inclusion2_sq _
  have hpartition : Q + D + L = Q ^ 2 := by
    have hh := fiberPair_moment_coefficient_partition K h
    rw [fiberPair_disjoint_count] at hh
    exact hh
  have hpartitionreal : (Q : ℝ) + (D : ℝ) + (L : ℝ) = (Q : ℝ) ^ 2 := by
    exact_mod_cast hpartition
  have hLreal : (L : ℝ) = (Q : ℝ) * ((Q : ℝ) - 1) - (D : ℝ) := by
    nlinarith only [hpartitionreal]
  have hdisjoint : 0 ≤ (Q : ℝ) * ((Q : ℝ) - 1) - (D : ℝ) := by
    rw [← hLreal]
    positivity
  have hmu : μ = (Q : ℝ) * p2 := by
    dsimp [μ, E]
    rw [embedded_fiberPair_first_moment K h r U embedding hinj hU]
    simp only [Nat.cast_mul, mul_div_assoc]
    simp only [Q, p2, containmentRatio, Nat.cast_mul]
  have hm2 : m2 = (Q : ℝ) * p2 + (D : ℝ) * p3 +
      ((Q : ℝ) * ((Q : ℝ) - 1) - (D : ℝ)) * p4 := by
    rw [← hLreal]
    dsimp [m2, E]
    rw [embedded_fiberPair_second_moment K h r U embedding hinj hU]
    simp only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
    simp only [Q, D, L, p2, p3, p4, containmentRatio, Nat.cast_mul]
  have hbase := MomentBounds.conditional_second_moment_bound
    Q D p2 p3 p4 q μ m2 (by positivity) (by positivity) hp2 hdisjoint
    hp3 hp4 hmu hm2
  have hchoose : h.choose 2 * 2 = h * (h - 1) := by
    cases h with
    | zero => simp
    | succ h => simpa using (Nat.succ_mul_choose_eq h 1).symm
  have hDnat : D ≤ 2 * h * Q := by
    dsimp [D, Q]
    calc
      K * h * (h - 1) * (h - 2) = K * (h.choose 2 * 2) * (h - 2) := by
        rw [hchoose]; ring
      _ ≤ K * (h.choose 2 * 2) * h :=
        Nat.mul_le_mul_left _ (Nat.sub_le h 2)
      _ = 2 * h * (K * h.choose 2) := by ring
  have hDreal : (D : ℝ) ≤ 2 * (h : ℝ) * (Q : ℝ) := by
    exact_mod_cast hDnat
  have hoverlap := mul_le_mul_of_nonneg_right hDreal (mul_nonneg hq hp2)
  have hoverlap' : (D : ℝ) * q * p2 ≤ 2 * (h : ℝ) * q * μ := by
    rw [hmu]
    nlinarith only [hoverlap]
  nlinarith only [hbase, hoverlap']

end ConcreteMomentBound

end PESS
