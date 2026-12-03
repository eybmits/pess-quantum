module

public import PESS.FixedLookup

@[expose] public section

/-! A fixed-round binary-search loop, exactly refining the recursive dictionary lookup. -/

namespace PESS.FixedLookupLoop

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

structure Registers where
  lo : ℕ
  len : ℕ
  found : ℕ

def entry {N : ℕ} (keys : Vector ℤ N) (mid : ℕ) : ℤ :=
  if h : mid < N then keys[mid] else 0

def step {N : ℕ} (keys : Vector ℤ N) (target : ℤ) (s : Registers) : Registers :=
  if s.len = 0 then s else
    let half := s.len / 2
    let mid := s.lo + half
    let key := entry keys mid
    { lo := if target < key then s.lo else mid + 1
      len := if target = key then 0 else if target < key then half else s.len - half - 1
      found := if target = key then mid + 1 else s.found }

def run {N : ℕ} (keys : Vector ℤ N) (target : ℤ) : ℕ → Registers → Registers
  | 0, s => s
  | k + 1, s => run keys target k (step keys target s)

theorem run_empty {N : ℕ} (keys : Vector ℤ N) (target : ℤ) (k lo found : ℕ) :
    run keys target k ⟨lo, 0, found⟩ = ⟨lo, 0, found⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [run, step] using ih

def encodedIndex {N : ℕ} (o : Option (Fin N)) : ℕ := (o.map (fun i => i.val + 1)).getD 0

theorem run_search {N : ℕ} (keys : Vector ℤ N) (target : ℤ) (k lo len : ℕ)
    (hb : lo + len ≤ N) (hk : len < 2 ^ k) :
    (run keys target k ⟨lo, len, 0⟩).found =
      encodedIndex (PESS.FixedLookup.search (fun i => keys[i]) target lo len hb).index := by
  induction k generalizing lo len with
  | zero =>
      have hz : len = 0 := by simpa using hk
      subst len
      simp [run, PESS.FixedLookup.search, encodedIndex]
  | succ k ih =>
      by_cases hz : len = 0
      · subst len
        simp [run_empty, PESS.FixedLookup.search, encodedIndex]
      have hhalf : len / 2 < len := Nat.div_lt_self (by omega) (by decide)
      have hmid : lo + len / 2 < N := by omega
      have hleft : len / 2 < 2 ^ k := by rw [pow_succ] at hk; omega
      have hright : len - len / 2 - 1 < 2 ^ k := by omega
      rw [run, step, ite_eq_right hz]
      dsimp only
      simp only [entry, hmid, ↓reduceDIte]
      rw [PESS.FixedLookup.search, dite_eq_right hz]
      dsimp only
      simp only [Fin.getElem_fin]
      by_cases heq : target = keys[lo + len / 2]
      · have hlt : ¬target < keys[lo + len / 2] := by omega
        simp [heq, hlt, run_empty, encodedIndex]
      · by_cases hlt : target < keys[lo + len / 2]
        · simp only [heq, hlt, ↓reduceIte]
          exact ih lo (len / 2) (by omega) hleft
        · simp only [heq, hlt, ↓reduceIte]
          exact ih (lo + len / 2 + 1) (len - len / 2 - 1) (by omega) hright

/-- Exactly logarithmically many uniformly executed rounds implement the
same index result as the existing recursive dictionary search. -/
theorem run_lookup {N : ℕ} (keys : Vector ℤ N) (target : ℤ) :
    (run keys target (N.log2 + 1) ⟨0, N, 0⟩).found =
      encodedIndex (PESS.FixedLookup.lookup (fun i : Fin N => keys[i]) target).index :=
  run_search keys target _ 0 N (by omega) Nat.lt_log2_self

theorem step_bound {N : ℕ} (keys : Vector ℤ N) (target : ℤ) (s : Registers)
    (hb : s.lo + s.len ≤ N) : (step keys target s).lo + (step keys target s).len ≤ N := by
  unfold step
  split_ifs with hz
  · exact hb
  · dsimp only
    have hhalf : s.len / 2 < s.len := Nat.div_lt_self (by omega) (by decide)
    split_ifs <;> omega

end PESS.FixedLookupLoop
