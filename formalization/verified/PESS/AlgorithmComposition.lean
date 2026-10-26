module

public import PESS.DenseAlgorithmLaw
public import PESS.QuantumUniformSolver

@[expose] public section

open scoped BigOperators

namespace PESS.AlgorithmComposition

open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.QuantumUniformSolver

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- Actual total postprocessing of every successful output; failure is retained. -/
noncomputable def push (p : Law (Option A)) (f : A → B) : Law (Option B) :=
  mapLaw p (Option.map f)

theorem push_success (p : Law (Option A)) (f : A → B) :
    success (push p f) = success p := by
  rw [push, success_expect, PESS.DenseAlgorithmLaw.map_expect, success_expect]
  congr 1
  funext o
  cases o <;> rfl

theorem push_support (p : Law (Option A)) (f : A → B) (goodA : A → Prop) (goodB : B → Prop)
    (hp : ∀x, ¬goodA x → p.weight (some x) = 0)
    (hf : ∀x, goodA x → goodB (f x)) :
    ∀y, ¬goodB y → (push p f).weight (some y) = 0 := by
  intro y hy
  apply map_weight_zero_of_support
  intro o ho
  cases o with
  | none => cases ho
  | some x =>
      have he : f x = y := Option.some.inj ho
      apply hp x
      intro hx
      exact hy (he ▸ hf x hx)

omit [Fintype B] [DecidableEq B] in
theorem success_then_first (a b : Law (Option A)) : success a ≤ success (thenLaw a b) := by
  simp only [success, PESS.ProbabilisticControl.attempt_sum_some]
  exact sub_le_sub_left (thenLaw_failure_le_first a b) 1

omit [Fintype B] [DecidableEq B] in
theorem success_then_second (a b : Law (Option A)) : success b ≤ success (thenLaw a b) := by
  simp only [success, PESS.ProbabilisticControl.attempt_sum_some]
  exact sub_le_sub_left (thenLaw_failure_le_second a b) 1

/-- Execute the finite list in order, stopping at the first successful output. -/
noncomputable def schedule : List (Law (Option A)) → Law (Option A)
  | [] => failLaw
  | p :: ps => thenLaw p (schedule ps)

theorem schedule_support (ps : List (Law (Option A))) (good : A → Prop)
    (hp : ∀p ∈ ps, ∀x, ¬good x → p.weight (some x) = 0) :
    ∀x, ¬good x → (schedule ps).weight (some x) = 0 := by
  induction ps with
  | nil => intro x hx; rfl
  | cons p ps ih =>
      apply thenLaw_support _ _ good (hp p (by simp))
      apply ih
      intro r hr
      exact hp r (List.mem_cons_of_mem _ hr)

theorem schedule_success_member (ps : List (Law (Option A)))
    (p : Law (Option A)) (hp : p ∈ ps) : success p ≤ success (schedule ps) := by
  induction ps with
  | nil => simp at hp
  | cons r rs ih =>
      rcases List.mem_cons.mp hp with h | h
      · subst r; exact success_then_first _ _
      · exact (ih h).trans (success_then_second _ _)

end PESS.AlgorithmComposition
