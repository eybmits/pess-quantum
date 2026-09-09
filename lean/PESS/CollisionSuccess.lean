import PESS.CollisionBound
import PESS.Parameters

/-!
# Explicit success probability for actual finite collision sampling

The main theorem connects the concrete finite event family, exact moment
counting, fixed-size sampling normalization, and rounded-parameter estimates.
Its conclusion is an actual cardinality ratio, not an abstract probability
variable with assumed first- or second-moment bounds.

Quantum-walk implementation and complexity are outside this theorem's scope.
-/

open scoped BigOperators

namespace PESS

section ActualSuccess

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cast_choose_two_from_descFactorial (h : ℕ) :
    (h.choose 2 : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 := by
  have hn : h.descFactorial 2 = 2 * h.choose 2 := by
    simpa using Nat.descFactorial_eq_factorial_mul_choose h 2
  have hr : (h.descFactorial 2 : ℝ) = 2 * (h.choose 2 : ℝ) := by
    exact_mod_cast hn
  rw [cast_descFactorial_two] at hr
  linarith

/-- Under the rounded cubic parameter conditions, a uniformly random
`r`-subset contains a pair from one of the embedded equal fibers with
probability at least `1 / (56 * R)`.

All moments and the probability are computed from the actual finite events.
No moment estimate or probability inequality is assumed in the statement. -/
theorem embedded_fiberPair_collision_probability
    (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (hU : ∀ e : FiberPair K h, (fiberPairPositions e).image embedding ⊆ U)
    (hK : 1 ≤ K) (hh : 2 ≤ h) (hKh : K * h ≤ U.card)
    (hB : 4 ≤ U.card) (hr : 2 ≤ r) (hrB : r ≤ U.card)
    (R : ℝ) (hR : 1 ≤ R) (hRr : R ≤ (r : ℝ)) (hr2 : (r : ℝ) ≤ 2 * R)
    (hcube : (K : ℝ) * (h : ℝ) ^ 2 * R ^ 3 = (U.card : ℝ) ^ 2) :
    let E := fixedSizeCollisionEvents U
      (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r
    1 / (56 * R) ≤ ((collisionSamples E).card : ℝ) / (U.card.choose r : ℝ) := by
  classical
  dsimp only
  let E := fixedSizeCollisionEvents U
    (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r
  let μ : ℝ := ((∑ S, eventMultiplicity E S : ℕ) : ℝ) / (U.card.choose r : ℝ)
  let m2 : ℝ := ((∑ S, (eventMultiplicity E S) ^ 2 : ℕ) : ℝ) /
    (U.card.choose r : ℝ)
  let ε : ℝ := ((collisionSamples E).card : ℝ) / (U.card.choose r : ℝ)
  change 1 / (56 * R) ≤ ε
  have hdenom : (0 : ℝ) < U.card.choose r := by
    exact_mod_cast Nat.choose_pos hrB
  have hμ : μ = Parameters.collisionMean U.card K h r := by
    dsimp [μ, E]
    rw [embedded_fiberPair_first_moment K h r U embedding hinj hU]
    simp only [Nat.cast_mul, mul_div_assoc]
    change (K : ℝ) * (h.choose 2 : ℝ) * containmentRatio U.card r 2 = _
    rw [containmentRatio_two U.card r hrB (by omega),
      cast_choose_two_from_descFactorial]
    dsimp [Parameters.collisionMean]
    ring
  have hparameters := Parameters.collision_mean_bounds
    (U.card : ℝ) (K : ℝ) (h : ℝ) R (r : ℝ)
    (by exact_mod_cast hB) (by exact_mod_cast hK) (by exact_mod_cast hh)
    (by exact_mod_cast hKh) hR (by exact_mod_cast hr) hRr hr2
    (by exact_mod_cast hrB) hcube
  rw [← hμ] at hparameters
  obtain ⟨hμlower, hμupper, hdensity⟩ := hparameters
  have hμnonneg : 0 ≤ μ := by dsimp [μ]; positivity
  have hεnonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hbound : m2 ≤ μ * (1 + 2 * ((h : ℝ) * (r : ℝ) / (U.card : ℝ))) + μ ^ 2 := by
    have hm := embedded_fiberPair_second_moment_bound
      K h r U embedding hinj hU hB hr hrB
    change m2 ≤ μ * (1 + 2 * (h : ℝ) * ((r : ℝ) / (U.card : ℝ))) + μ ^ 2 at hm
    simpa only [mul_div_assoc, mul_assoc] using hm
  have hseven : m2 ≤ 7 * μ :=
    MomentBounds.conditional_second_moment_le_seven_mu
      μ m2 ((h : ℝ) * (r : ℝ) / (U.card : ℝ))
      hμnonneg hμupper hdensity hbound
  have hsecond : μ ^ 2 ≤ ε * m2 := by
    dsimp only [μ, ε, m2]
    rw [sum_eventMultiplicity E, sum_eventMultiplicity_sq E]
    exact normalized_collision_second_moment E (U.card.choose r : ℝ) hdenom
  exact MomentBounds.conditional_success_probability
    R μ m2 ε (by linarith) hμlower hεnonneg hseven hsecond

variable {β : Type*} [DecidableEq β]

/-- Fixed-size samples witnessing an actual equality of values at distinct
positions.  Additional collisions outside the selected fibers are included. -/
def equalValueCollisionSamples (U : Finset α) (r : ℕ) (f : α → β) :
    Finset (Finset α) :=
  (U.powersetCard r).filter fun S =>
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y

/-- Every selected equal-fiber pair is an actual value collision. -/
theorem selected_fiber_collision_is_value_collision
    (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (f : α → β)
    (hconstant : ∀ k i j, f (embedding (k, i)) = f (embedding (k, j))) :
    collisionSamples (fixedSizeCollisionEvents U
      (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r) ⊆
        equalValueCollisionSamples U r f := by
  classical
  intro S hS
  obtain ⟨e, he⟩ : ∃ e : FiberPair K h,
      S ∈ fixedSizeCollisionEvents U
        (fun e => (fiberPairPositions e).image embedding) r e := by
    simpa [collisionSamples] using hS
  obtain ⟨hsize, hsubset⟩ := Finset.mem_filter.mp he
  obtain ⟨i, j, hij, hedge⟩ := Finset.card_eq_two.mp e.2.property
  have hi : (e.1, i) ∈ fiberPairPositions e :=
    (mem_fiberPairPositions e (e.1, i)).mpr ⟨rfl, by rw [hedge]; simp⟩
  have hj : (e.1, j) ∈ fiberPairPositions e :=
    (mem_fiberPairPositions e (e.1, j)).mpr ⟨rfl, by rw [hedge]; simp⟩
  apply Finset.mem_filter.mpr
  refine ⟨hsize, embedding (e.1, i),
    hsubset (Finset.mem_image_of_mem embedding hi), embedding (e.1, j),
    hsubset (Finset.mem_image_of_mem embedding hj), ?_, hconstant e.1 i j⟩
  intro hxy
  exact hij (congrArg Prod.snd (hinj hxy))

/-- The success bound for the actual value-equality marking predicate. -/
theorem equal_value_collision_probability
    (K h r : ℕ) (U : Finset α)
    (embedding : (Fin K × Fin h) → α) (hinj : Function.Injective embedding)
    (hU : ∀ e : FiberPair K h, (fiberPairPositions e).image embedding ⊆ U)
    (f : α → β)
    (hconstant : ∀ k i j, f (embedding (k, i)) = f (embedding (k, j)))
    (hK : 1 ≤ K) (hh : 2 ≤ h) (hKh : K * h ≤ U.card)
    (hB : 4 ≤ U.card) (hr : 2 ≤ r) (hrB : r ≤ U.card)
    (R : ℝ) (hR : 1 ≤ R) (hRr : R ≤ (r : ℝ)) (hr2 : (r : ℝ) ≤ 2 * R)
    (hcube : (K : ℝ) * (h : ℝ) ^ 2 * R ^ 3 = (U.card : ℝ) ^ 2) :
    1 / (56 * R) ≤
      ((equalValueCollisionSamples U r f).card : ℝ) / (U.card.choose r : ℝ) := by
  classical
  have hbase := embedded_fiberPair_collision_probability K h r U
    embedding hinj hU hK hh hKh hB hr hrB R hR hRr hr2 hcube
  have hcard := Finset.card_le_card
    (selected_fiber_collision_is_value_collision K h r U embedding hinj f hconstant)
  have hcardreal :
      ((collisionSamples (fixedSizeCollisionEvents U
        (fun e : FiberPair K h => (fiberPairPositions e).image embedding) r)).card : ℝ) ≤
      ((equalValueCollisionSamples U r f).card : ℝ) := by
    exact_mod_cast hcard
  exact hbase.trans (div_le_div_of_nonneg_right hcardreal (by positivity))

end ActualSuccess

end PESS
