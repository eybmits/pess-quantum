import PESSProof.Fibers

/-!
# Executable integer PESS reference solver

A subset is its Boolean membership mask in the original coordinate order.
The solver searches the finite list of masks and returns two different masks
whose original natural-valued subset sums are equal. This reference
implementation carries no time or space claim for the quantum algorithms.
-/
namespace PESSProof.Integer

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem masks_length (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_masks_iff (n : Nat) (w : List Bool) : w ∈ masks n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [masks]
  | succ n ih =>
    cases w with
    | nil => simp [masks]
    | cons b w => cases b <;> simp [masks, ih]

private theorem prefix_nodup (b : Bool) (ws : List (List Bool)) (hn : ws.Nodup) :
    (ws.map (b :: ·)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h := List.nodup_cons.mp hn
    simp [List.nodup_cons, h.1, ih h.2]

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨prefix_nodup false _ ih, prefix_nodup true _ ih, ?_⟩
    intro u hu v hv
    obtain ⟨u',_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    simp

def selectedSum : List Nat → List Bool → Nat
  | w :: ws, b :: bs => (if b then w else 0) + selectedSum ws bs
  | _, _ => 0

theorem selectedSum_le (ws : List Nat) (bits : List Bool) : selectedSum ws bits ≤ ws.sum := by
  induction ws generalizing bits with
  | nil => simp [selectedSum]
  | cons w ws ih =>
    cases bits with
    | nil => simp [selectedSum]
    | cons b bs =>
      cases b <;> simp only [selectedSum, Bool.false_eq_true, ite_false, ite_true,
        Nat.zero_add, List.sum_cons]
      · exact Nat.le_trans (ih bs) (Nat.le_add_left _ _)
      · exact Nat.add_le_add_left (ih bs) w

def samePartner (ws : List Nat) (x y : List Bool) : Bool :=
  decide (x ≠ y ∧ selectedSum ws x = selectedSum ws y)

/-- Exhaustive early-exit search. A second occurrence of an input is excluded. -/
def solve (ws : List Nat) : Option (List Bool × List Bool) :=
  let domain := masks ws.length
  domain.findSome? (fun x => (domain.find? (samePartner ws x)).map (fun y => (x,y)))

def Solution (ws : List Nat) (pair : List Bool × List Bool) : Prop :=
  pair.1.length = ws.length ∧ pair.2.length = ws.length ∧ pair.1 ≠ pair.2 ∧
    selectedSum ws pair.1 = selectedSum ws pair.2

theorem solve_sound {ws : List Nat} {uv : List Bool × List Bool} (h : solve ws = some uv) :
    Solution ws uv := by
  unfold solve at h
  obtain ⟨x,hx,hpair⟩ := List.exists_of_findSome?_eq_some h
  cases he : (masks ws.length).find? (samePartner ws x) with
  | none => simp [he] at hpair
  | some y =>
    simp only [he, Option.map_some, Option.some.injEq] at hpair
    subst uv
    have hy := List.mem_of_find?_eq_some he
    have hvalid := List.find?_some he
    exact ⟨(mem_masks_iff _ _).mp hx,(mem_masks_iff _ _).mp hy,
      by simpa [samePartner] using hvalid⟩

/-- The original strict promise is equivalent to there being fewer possible
    numerical subset sums than membership masks. -/
def Promise (ws : List Nat) : Prop := ws.sum + 1 < 2^ws.length

theorem promise_iff (ws : List Nat) : Promise ws ↔ ws.sum < 2^ws.length - 1 := by
  unfold Promise
  omega

theorem solve_complete (ws : List Nat) (hp : Promise ws) :
    ∃ pair, solve ws = some pair ∧ Solution ws pair := by
  let domain := masks ws.length
  let ks := List.range (ws.sum + 1)
  have hbounds : ∀ x ∈ domain, selectedSum ws x ∈ ks := by
    intro x _; apply List.mem_range.mpr; have := selectedSum_le ws x; omega
  have hsize : ks.length < domain.length := by
    simpa [ks,domain,masks_length,Promise] using hp
  obtain ⟨x,hx,y,hy,heq,hne⟩ := Fibers.pigeonhole_pair domain (selectedSum ws) ks
    (masks_nodup _) List.nodup_range hbounds hsize
  have partnerHere : (domain.find? (samePartner ws x)).isSome := by
    exact List.find?_isSome.mpr ⟨y,hy, by simp [samePartner,hne,heq]⟩
  have found : (solve ws).isSome := by
    apply List.findSome?_isSome_iff.mpr
    exact ⟨x,hx,by simpa using partnerHere⟩
  cases hs : solve ws with
  | none => simp [hs] at found
  | some pair => exact ⟨pair,rfl, solve_sound hs⟩

end PESSProof.Integer
