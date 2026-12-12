import Analysis.FiniteAbelianCircuitSampler
import Analysis.FiniteAbelianCollisionSearch

/-! A measured collision solver. Neither the guesses nor the stopping
rule require knowing the excess. Every scale uses fresh attempts. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open DenseBin DenseAlgorithmLaw SearchExecution ProbabilisticControl AlgorithmComposition QuantumUniformSolver
local notation "Q₀" => Fintype.card (Group q)
local notation "M₀" => (∏ i,d i)
local notation "V₀" => value d a
local notation "F₀" => FiniteAbelianSampler.surplus d a

theorem surplus_bounds (hp : Q₀ < M₀) : 0 < F₀ ∧ F₀ ≤ M₀ := by
  have H : ExcessProfile.population (FiniteAbelianSampler.counts d a) = M₀ := by
    have fiber (v : Group q) : FiniteAbelianSampler.counts d a v = ∑ x, if V₀ x = v then 1 else 0 := by
      simp [FiniteAbelianSampler.counts,FiniteAbelianExcess.multiplicity]
      congr 1
      ext x
      simp
    unfold ExcessProfile.population
    simp_rw [fiber]
    rw [Finset.sum_comm]
    simp
  constructor
  · have K := ExcessProfile.population_add_holes (FiniteAbelianSampler.counts d a)
    unfold FiniteAbelianSampler.surplus
    omega
  · rw [←H]
    exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)

section OnDigits
variable [∀ i, NeZero (d i)]

def stage (B : ℕ) := retryLaw (onePass (V₀) (FiniteAbelianCircuitSampler.sampler q d a B)) 320

def solve := schedule ((guessSchedule M₀).map (stage q d a))

theorem solve_valid : ∀ z, ¬valid (V₀) z → (solve q d a).weight (some z) = 0 := by
  apply schedule_support
  intro p hp
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hp
  exact retry_preserves_support _ _ (onePass_valid (V₀) _) 320

theorem solve_success (hp : Q₀ < M₀) : (2:ℝ)/3 ≤ success (solve q d a) := by
  obtain ⟨lo,hi⟩ := surplus_bounds q d a hp
  obtain ⟨B,mem,pos,h₁,h₂⟩ := guessSchedule_has_correct_scale M₀ F₀ lo hi
  refine le_trans ?_ (schedule_success_member _ (stage q d a B) (List.mem_map_of_mem mem))
  exact repeated_success _ _ (FiniteAbelianCircuitSampler.success q d a B pos hp.le h₁ h₂)

end OnDigits

theorem order_pos : 1 ≤ Q₀ := Fintype.card_pos

def shrunk (_hp : Q₀ < M₀) := front d (scan d Q₀ m).1

theorem shrink_spec (hp : Q₀ < M₀) :
    (∀ i, shrunk q d hp i ≤ d i) ∧ Q₀ < ∏ i,shrunk q d hp i ∧
      (∏ i,shrunk q d hp i) ≤ Q₀*(∑ i,d i) :=
  by
    rw [shrunk,scan_cut d Q₀ (order_pos q) hp]
    exact cut_bounds d _ (order_pos q) hp

instance shrunk_pos (hp : Q₀ < M₀) (i : Fin m) : NeZero (shrunk q d hp i) :=
  ⟨(positive_digits _ (shrink_spec q d hp).2.1 i).ne'⟩

def liftPair (hp : Q₀ < M₀) (xy : Digits (shrunk q d hp) × Digits (shrunk q d hp)) : Digits d × Digits d :=
  (extend d (shrunk q d hp) (shrink_spec q d hp).1 xy.1,extend d (shrunk q d hp) (shrink_spec q d hp).1 xy.2)

def original (hp : Q₀ < M₀) : Law (Option (Digits d × Digits d)) := push (solve q (shrunk q d hp) (restrictLists q d a (shrunk q d hp) (shrink_spec q d hp).1)) (liftPair q d hp)

theorem original_correct (hp : Q₀ < M₀) : (2:ℝ)/3 ≤ success (original q d a hp) ∧
    ∀ z, ¬valid (V₀) z → (original q d a hp).weight (some z) = 0 := by
  constructor
  · rw [original,push_success]
    exact solve_success q _ _ (shrink_spec q d hp).2.1
  · apply push_support _ _ _ _ (solve_valid q _ _)
    intro z h
    exact ⟨fun he => h.1 (extend_inj d (shrunk q d hp) (shrink_spec q d hp).1 he),h.2⟩

end
end PESS.FiniteAbelianCollision
