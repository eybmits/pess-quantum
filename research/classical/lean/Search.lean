import Schedule
import TypicalWaste
import Overflow

/-!
The actual input determines the schedule, the label and the list cap.
The only analytical assumptions used by the failure bound below are the
population tests and a uniform bound on the pair contribution.
-/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open ClassicalTree ClassicalTree.Execution Parameters Filter Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

def plan (m : ℕ) := Encoding.concrete (settings m) m (cap m) (cap_pos m)

def instanceOf (a : Point (m+6)) :=
  let P := settings m
  labelled (first a) (decode P.a P.b P.c P.d (lastSix a))

theorem read_lt {P : Params} (l : Label P) (i j : ℕ) :
    read l i j < modulus P i := by
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [read, modulus]
    split
    · exact Fin.isLt _
    · exact NeZero.pos _
  | _+4 => exact Nat.zero_lt_one

theorem contents (a : Point (m+6)) :
    output (instanceOf a) (cap m) = capped (instanceOf a) (plan m).cap :=
  correct _ _ (read_lt _)

theorem records (a : Point (m+6)) :
    (run (instanceOf a) (cap m)).visits + (output (instanceOf a) (cap m)).card ≤
    20000 * (m+1)^300 * 2^((19980*m+99999)/100000) := by
  rw [mul_assoc]
  exact record_bound _ (by unfold left; omega) (by unfold right; omega)

/-- A scan of the final batch stops at the first successful check. -/
def search (a : Point (m+6)) :=
  (output (instanceOf a) (cap m)).toList.find? (fun x => decide (collision (instanceOf a) x))

theorem sound (a : Point (m+6)) (x : Block (left m) (right m) 4)
    (h : search a = some x) :
    Disjoint (answer x 1) (answer x (-1)) ∧ answer x 1 ≠ answer x (-1) ∧
    ∑ i ∈ answer x 1, a i = ∑ i ∈ answer x (-1), a i := by
  unfold search at h
  have hh := List.find?_some h
  have hc : collision (instanceOf a) x := of_decide_eq_true hh
  obtain ⟨hd,hn,he⟩ := hc
  refine ⟨(Finset.disjoint_map _).mpr hd, mt Finset.map_inj.mp hn, ?_⟩
  let P := settings m
  let l := decode P.a P.b P.c P.d (lastSix a)
  rw [answer_sum a l, answer_sum a l]
  exact he

theorem none_iff (a : Point (m+6)) :
    search a = none ↔ failed (settings m) (success (plan m)) a := by
  rw [search, contents, List.find?_eq_none]
  simp only [Finset.mem_toList, failed, success, not_exists, not_and]
  exact forall_congr' fun x => forall_congr' fun _ => not_congr decide_eq_true_iff

def PairEstimate : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ m in atTop,
    ∀ q ∈ boxes (side (settings m) m) (budget m), (trial (plan m) q).second ≤ ε m

theorem success_limit (hr : Typical.Rates) (hp : PairEstimate) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      search a.val = none)) atTop (𝓝 0) := by
  obtain ⟨ε,he,hb⟩ := hp
  have hh : (fun m => fraction (fun a : Legal (m+6) (budget m) => search a.val = none)) =
      (fun m => fraction (fun a : Legal (m+6) (budget m) =>
        failed (settings m) (success (plan m)) a.val)) := by
    funext m
    apply congrArg fraction
    funext a
    exact propext (none_iff a.val)
  rw [hh]
  apply Encoding.two_moments settings cap cap_pos p₀ p₁ p₂ p₃ sizes hr
    ε Peak.error he Peak.error_limit
  filter_upwards [sizes,hb,eventually_ge_atTop 3] with m hs hv hm q hq
  exact ⟨hv q hq, Peak.overflow_bound _ _ hs hm rfl⟩

set_option pp.fullNames true
#print axioms contents
#print axioms records
#print axioms sound
#print axioms none_iff
#print axioms success_limit
end
end PESS.ClassicalBridge.Matrices.Search
