module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact binary search in a fixed coherent-read table

The table is an array interface `Fin N -> Int`. Each recursive step reads
one record and returns both its result and its actual number of probes.
Functional correctness is proved for a strictly sorted table. This does
not yet prove the preprocessing sort or a reversible circuit compilation.
-/

namespace PESS.FixedLookup

structure Result (N : ℕ) where
  index : Option (Fin N)
  probes : ℕ

def search {N : ℕ} (table : Fin N → ℤ) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) : Result N :=
  if hn : len = 0 then ⟨none, 0⟩
  else
    let mid : Fin N := ⟨lo + len / 2, by
      have : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      omega⟩
    let entry := table mid
    if target = entry then ⟨some mid, 1⟩
    else if target < entry then
      let next := search table target lo (len / 2) (by omega)
      ⟨next.index, next.probes + 1⟩
    else
      let next := search table target (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
      ⟨next.index, next.probes + 1⟩
termination_by len
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
  · omega

theorem search_correct {N : ℕ} (table : Fin N → ℤ) (hmono : StrictMono table)
    (target : ℤ) (lo len : ℕ) (hbound : lo + len ≤ N) (i : Fin N) :
    (search table target lo len hbound).index = some i ↔
      lo ≤ i.val ∧ i.val < lo + len ∧ table i = target := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    by_cases hn : len = 0
    · subst len
      simp [search]
      omega
    rw [search, dite_eq_right hn]
    dsimp only
    split_ifs with heq hlt
    · dsimp only
      constructor
      · intro h
        have hi : (⟨lo + len / 2, by omega⟩ : Fin N) = i := Option.some.inj h
        have hiv := congrArg Fin.val hi
        change lo + len / 2 = i.val at hiv
        have hhalf : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        refine ⟨by omega, by omega, ?_⟩
        rw [← hi]
        exact heq.symm
      · rintro ⟨hlo, hhi, hkey⟩
        apply congrArg some
        apply hmono.injective
        exact heq.symm.trans hkey.symm
    · dsimp only
      rw [ih (len / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      constructor
      · rintro ⟨hlo, hhi, hkey⟩
        exact ⟨hlo, by omega, hkey⟩
      · rintro ⟨hlo, hhi, hkey⟩
        have hmid : i < (⟨lo + len / 2, by omega⟩ : Fin N) :=
          hmono.lt_iff_lt.mp (by simpa only [hkey] using hlt)
        exact ⟨hlo, hmid, hkey⟩
    · dsimp only
      have hsmaller : len - len / 2 - 1 < len := by omega
      rw [ih _ hsmaller]
      have hhalf : len / 2 < len := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      constructor
      · rintro ⟨hlo, hhi, hkey⟩
        exact ⟨by omega, by omega, hkey⟩
      · rintro ⟨hlo, hhi, hkey⟩
        have hmid : (⟨lo + len / 2, by omega⟩ : Fin N) < i := by
          apply hmono.lt_iff_lt.mp
          rw [hkey]
          omega
        have hmidNat : lo + len / 2 < i.val := hmid
        exact ⟨by omega, by omega, hkey⟩

theorem search_probe_bound {N : ℕ} (table : Fin N → ℤ) (target : ℤ)
    (lo len : ℕ) (hbound : lo + len ≤ N) :
    (search table target lo len hbound).probes ≤ len.log2 + 1 := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    by_cases hn : len = 0
    · subst len
      simp [search]
    rw [search, dite_eq_right hn]
    dsimp only
    split_ifs with heq hlt
    · simp
    · dsimp only
      by_cases hlen : 2 ≤ len
      · have h := ih (len / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) lo (by omega)
        rw [Nat.log2_def len, ite_eq_left hlen]
        omega
      · have hlen1 : len = 1 := by omega
        subst len
        simp [search, Nat.log2_def]
    · dsimp only
      have hs : len - len / 2 - 1 < len := by omega
      have h := ih _ hs (lo + len / 2 + 1) (by omega)
      by_cases hlen : 2 ≤ len
      · have hhalf : 0 < len / 2 := Nat.div_pos hlen (by decide)
        have hlog : (len - len / 2 - 1).log2 ≤ (len / 2).log2 := by
          by_cases hz : len - len / 2 - 1 = 0
          · simp [hz]
          · apply (Nat.le_log2 hhalf.ne').mpr
            exact (Nat.log2_self_le hz).trans (by omega)
        rw [Nat.log2_def len, ite_eq_left hlen]
        omega
      · have hlen1 : len = 1 := by omega
        subst len
        simp [search, Nat.log2_def]

def lookup {N : ℕ} (table : Fin N → ℤ) (target : ℤ) : Result N :=
  search table target 0 N (by omega)

theorem lookup_correct {N : ℕ} (table : Fin N → ℤ) (hmono : StrictMono table)
    (target : ℤ) (i : Fin N) :
    (lookup table target).index = some i ↔ table i = target := by
  simpa only [lookup, zero_le, zero_add, i.isLt, true_and] using
    search_correct table hmono target 0 N (by omega) i

theorem lookup_probe_bound {N : ℕ} (table : Fin N → ℤ) (target : ℤ) :
    (lookup table target).probes ≤ N.log2 + 1 :=
  search_probe_bound table target 0 N (by omega)

end PESS.FixedLookup
