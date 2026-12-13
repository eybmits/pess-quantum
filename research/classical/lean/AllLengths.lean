import Success
import Mathlib.Data.List.Sublists

/-! Express the result with n input weights. The finitely many lengths
below sixteen are handled by bounded exhaustive search. -/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalTree ClassicalTree.Execution
open Filter Topology
set_option maxHeartbeats 600000
variable {n m : ℕ}

abbrev Instance (n : ℕ) := Legal n (2^n-2)
abbrev Answer (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def pairs (n : ℕ) : List (Answer n) :=
  let s := (List.finRange n).sublists.map List.toFinset
  s ×ˢ s

def small (a : Point n) : Option (Answer n) :=
  (pairs n).find? fun p => decide (Disjoint p.1 p.2 ∧ p.1 ≠ p.2 ∧
    ∑ i ∈ p.1, a i = ∑ i ∈ p.2, a i)

theorem small_sound (a : Point n) (p : Answer n) (h : small a = some p) :
    solution a p := by
  unfold small at h
  have hh := List.find?_some h
  unfold solution
  exact of_decide_eq_true hh

theorem small_cost (hn : n < 16) : (pairs n).length ≤ 2^30 := by
  unfold pairs
  dsimp only
  rw [List.length_product,List.length_map,List.length_sublists,
    List.length_finRange,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

abbrev Procedure := ∀ m : ℕ, Point (m+6) → List (Record m)

def solve (f : Procedure) (n : ℕ) (a : Point n) : Option (Answer n) :=
  match n, a with
  | m+6, x => if m < 10 then small x else (f m x).head?.map extract
  | 0, x => small x
  | 1, x => small x
  | 2, x => small x
  | 3, x => small x
  | 4, x => small x
  | 5, x => small x

open Classical in
def refines (f : Procedure) : Prop :=
  ∀ m (a : Instance (m+6)), (f m a.val).toFinset = output (instanceOf a.val) (cap m)

theorem solve_sound (f : Procedure) (hf : refines f) (n : ℕ)
    (a : Instance n) (p : Answer n) (h : solve f n a.val = some p) :
    solution a.val p := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact small_sound _ _ h
  | m+6 =>
    rw [solve] at h
    split at h
    · exact small_sound _ _ h
    · exact list_sound a.val _ (hf m a) _ h

theorem solve_limit (f : Procedure) (hf : refines f) :
    Tendsto (fun n => fraction (fun a : Instance n => solve f n a.val = none)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 6]
  refine vanishing_empty.congr' ?_
  filter_upwards [eventually_ge_atTop 10] with m hm
  apply congrArg fraction
  funext a
  apply propext
  rw [solve,ite_eq_right (not_lt.mpr hm)]
  exact (list_empty _ _ (hf m a)).symm

open Classical in
theorem complement {α : Type} [Fintype α] (h : 0 < Fintype.card α) (p : α → Prop) :
    fraction (fun x => ¬p x) = 1 - fraction p := by
  unfold fraction count
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _),
    sub_div,div_self (Nat.cast_pos.mpr h : (0:ℝ) < _).ne']

theorem success_probability (f : Procedure) (hf : refines f) :
    Tendsto (fun n => fraction (fun a : Instance n =>
      ∃ p, solve f n a.val = some p ∧ solution a.val p)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (solve_limit f hf)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hcard : 0 < Fintype.card (Instance n) := by
    rw [legal_card]
    apply Nat.choose_pos
    suffices n+2 ≤ 2^n by omega
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  change 1 - fraction _ = _
  rw [← complement hcard]
  apply congrArg fraction
  funext a
  apply propext
  constructor
  · intro hn'
    cases he : solve f n a.val with
    | none => exact (hn' he).elim
    | some p => exact ⟨p,rfl,solve_sound f hf _ _ _ he⟩
  · rintro ⟨p,hp,_⟩
    rw [hp]
    exact nofun

set_option pp.fullNames true
#print axioms small_sound
#print axioms small_cost
#print axioms solve_sound
#print axioms solve_limit
#print axioms success_probability
end PESS.ClassicalBridge.Matrices.Search
