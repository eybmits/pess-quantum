module

public import PESS.ClassicalCoordinates
public import PESS.FixedLookup

@[expose] public section

/-!
# Counted binary lookup with computed record keys

The captured table is read directly.  Every comparison key is computed by
the supplied counted record routine, and every recursive step records the
index arithmetic and comparisons of `FixedLookup.search`.
-/

namespace PESS.ClassicalFixedLookup

open ClassicalCoordinates

set_option maxHeartbeats 1200000

def search {N : ℕ} (key : Fin N → Run ℤ) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) : Run (FixedLookup.Result N) :=
  if hn : len = 0 then ⟨⟨none, 0⟩, [.compare, .write]⟩
  else
    let mid : Fin N := ⟨lo + len / 2, by
      have : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      omega⟩
    let entry := key mid
    let localTrace := [.compare, .divide, .add] ++ entry.trace ++
      [.compare, .compare, .add, .subtract, .subtract, .write]
    if target = entry.value then ⟨⟨some mid, 1⟩, localTrace⟩
    else if target < entry.value then
      let next := search key target lo (len / 2) (by omega)
      ⟨⟨next.value.index, next.value.probes + 1⟩, localTrace ++ next.trace⟩
    else
      let next := search key target (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
      ⟨⟨next.value.index, next.value.probes + 1⟩, localTrace ++ next.trace⟩
termination_by len
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
  · omega

theorem search_value {N : ℕ} (key : Fin N → Run ℤ) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) :
    (search key target lo len hbound).value =
      FixedLookup.search (fun i => (key i).value) target lo len hbound := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    by_cases hn : len = 0
    · subst len
      rw [search, FixedLookup.search]
      simp
    rw [search, FixedLookup.search, dif_neg hn, dif_neg hn]
    dsimp only
    split_ifs with heq hlt
    · rfl
    · rw [ih (len / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
    · rw [ih (len - len / 2 - 1) (by omega)]

theorem search_cost {N K : ℕ} (key : Fin N → Run ℤ)
    (hkey : ∀i, (key i).cost ≤ K) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) :
    (search key target lo len hbound).cost ≤
      (K + 12) * (search key target lo len hbound).value.probes + 2 := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    by_cases hn : len = 0
    · subst len
      simp [search, Run.cost]
    have hhalf : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    let mid : Fin N := ⟨lo + len / 2, by omega⟩
    have hk := hkey mid
    dsimp only [mid] at hk
    rw [search, dif_neg hn]
    dsimp only
    split_ifs with heq hlt
    · simp only [Run.cost, List.length_append, List.length_cons, List.length_nil]
      simp only [Run.cost] at hk
      omega
    · have hi := ih (len / 2) hhalf lo (by omega)
      simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at hi hk ⊢
      change (key mid).trace.length ≤ K at hk
      nlinarith
    · have hi := ih (len - len / 2 - 1) (by omega) (lo + len / 2 + 1) (by omega)
      simp only [Run.cost, List.length_append, List.length_cons, List.length_nil] at hi hk ⊢
      change (key mid).trace.length ≤ K at hk
      nlinarith

def lookup {N : ℕ} (key : Fin N → Run ℤ) (target : ℤ) : Run (FixedLookup.Result N) :=
  search key target 0 N (by omega)

theorem lookup_value {N : ℕ} (key : Fin N → Run ℤ) (target : ℤ) :
    (lookup key target).value = FixedLookup.lookup (fun i => (key i).value) target :=
  search_value key target 0 N (by omega)

theorem lookup_cost {N K : ℕ} (key : Fin N → Run ℤ)
    (hkey : ∀i, (key i).cost ≤ K) (target : ℤ) :
    (lookup key target).cost ≤ (K + 12) * (N.log2 + 1) + 2 := by
  have h := search_cost key hkey target 0 N (by omega)
  rw [search_value] at h
  exact h.trans (by gcongr; exact FixedLookup.lookup_probe_bound _ _)

end PESS.ClassicalFixedLookup
