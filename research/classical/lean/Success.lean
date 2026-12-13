import PopulationRates
import PairEstimate

/-! Uniform legal-input success without moment or numerical hypotheses.
Every block in the final list is a valid solution, in any output order. -/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open ClassicalTree ClassicalTree.Execution Parameters Filter Topology Classical
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ}

def solution {n : ℕ} (a : Point n) (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
  Disjoint p.1 p.2 ∧ p.1 ≠ p.2 ∧ ∑ i ∈ p.1, a i = ∑ i ∈ p.2, a i

abbrev Record (m : ℕ) := Block (left m) (right m) 4

def extract (x : Record m) := (answer x 1, answer x (-1))

theorem valid (a : Point (m+6)) (x : Record m) (hx : x ∈ output (instanceOf a) (cap m)) :
    solution a (extract x) := by
  rw [contents] at hx
  obtain ⟨hd,hn,he⟩ := ClassicalTree.recover _ _ _ hx
  refine ⟨(Finset.disjoint_map _).mpr hd, mt Finset.map_inj.mp hn, ?_⟩
  let P := settings m
  let l := decode P.a P.b P.c P.d (lastSix a)
  change ∑ i ∈ answer x 1, a i = ∑ i ∈ answer x (-1), a i
  rw [answer_sum a l, answer_sum a l]
  exact he

theorem empty_iff (a : Point (m+6)) :
    output (instanceOf a) (cap m) = ∅ ↔ search a = none := by
  rw [none_iff,contents]
  change _ ↔ ¬∃ x ∈ capped (instanceOf a) (plan m).cap, collision (instanceOf a) x
  constructor
  · intro he
    simp [he]
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    exact h ⟨x,hx,ClassicalTree.recover _ _ _ hx⟩

theorem vanishing_failure :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      search a.val = none)) atTop (𝓝 0) :=
  success_limit Typical.rates Pairs.estimate

theorem vanishing_empty :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      output (instanceOf a.val) (cap m) = ∅)) atTop (𝓝 0) := by
  refine vanishing_failure.congr' (Eventually.of_forall fun m => ?_)
  apply congrArg fraction
  funext a
  exact propext (empty_iff _).symm

theorem list_sound (a : Point (m+6)) (l : List (Record m))
    (hl : l.toFinset = output (instanceOf a) (cap m))
    (p : Finset (Fin (m+6)) × Finset (Fin (m+6))) (hp : l.head?.map extract = some p) :
    solution a p := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have h : extract x = p := Option.some.inj hp
    rw [← h]
    apply valid
    rw [← hl]
    simp

theorem list_empty (a : Point (m+6)) (l : List (Record m))
    (hl : l.toFinset = output (instanceOf a) (cap m)) :
    l.head?.map extract = none ↔ output (instanceOf a) (cap m) = ∅ := by
  rw [← hl]
  cases l <;> simp

set_option pp.fullNames true
#print axioms valid
#print axioms empty_iff
#print axioms vanishing_failure
#print axioms vanishing_empty
#print axioms list_sound
#print axioms list_empty
end
end PESS.ClassicalBridge.Matrices.Search
