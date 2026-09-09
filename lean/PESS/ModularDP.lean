import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
Exact signed modular subset-sum counting and a constructive unranking interface.

`count` specifies the entries of the modular counting table. `unrank` follows
one include/exclude branch per input position. The finite correctness theorems
below do not by themselves establish a QRAQM circuit, polynomial bit-operation
costs, table tabulation costs, or a clean reversible implementation.
-/
namespace PESS.ModularDP

/-- A Boolean mask denotes an indexed subset, including when weights repeat. -/
def selectedSum : List ℤ → List Bool → ℤ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + selectedSum ws bs

/-- The exact include/exclude table recurrence, allowing signed integer weights. -/
def count (p : ℕ) : List ℤ → ℤ → ℕ
  | [], t => if t % p = 0 then 1 else 0
  | w :: ws, t => count p ws t + count p ws (t - w)

/-- Ordered indexed-subset solutions. This is a mathematical enumeration used
only to specify and prove the indexing interface, not the proposed algorithm. -/
def solutions (p : ℕ) : List ℤ → ℤ → List (List Bool)
  | [], t => if t % p = 0 then [[]] else []
  | w :: ws, t =>
      (solutions p ws t).map (false :: ·) ++
      (solutions p ws (t - w)).map (true :: ·)

/-- Recursive unranking specification using count entries: exclude, then include.
An efficient realization must tabulate these entries; this definition does not
claim that recursively recomputing `count` has polynomial cost. -/
def unrank (p : ℕ) : List ℤ → ℤ → ℕ → Option (List Bool)
  | [], t, j => if t % p = 0 ∧ j = 0 then some [] else none
  | w :: ws, t, j =>
      if j < count p ws t then
        (unrank p ws t j).map (false :: ·)
      else
        (unrank p ws (t - w) (j - count p ws t)).map (true :: ·)

/-- Inverse indexing using the same count entries, with one mask bit per level. -/
def rank (p : ℕ) : List ℤ → ℤ → List Bool → Option ℕ
  | [], t, [] => if t % p = 0 then some 0 else none
  | [], _, _ :: _ => none
  | _ :: _, _, [] => none
  | _ :: ws, t, false :: bs => rank p ws t bs
  | w :: ws, t, true :: bs =>
      (rank p ws (t - w) bs).map (count p ws t + ·)

@[simp] theorem count_nil (p : ℕ) (t : ℤ) :
    count p [] t = if t % p = 0 then 1 else 0 := rfl

@[simp] theorem count_cons (p : ℕ) (w : ℤ) (ws : List ℤ) (t : ℤ) :
    count p (w :: ws) t = count p ws t + count p ws (t - w) := rfl

/-- Table entries depend only on the target residue. -/
theorem count_congr (p : ℕ) (ws : List ℤ) (t u : ℤ)
    (h : t % p = u % p) : count p ws t = count p ws u := by
  induction ws generalizing t u with
  | nil => simp [count, h]
  | cons w ws ih =>
      simp only [count]
      rw [ih t u h, ih (t - w) (u - w) (by simp [Int.sub_emod, h])]

/-- The table recurrence is unchanged when its shifted target is reduced modulo p. -/
theorem count_cons_mod (p : ℕ) (w : ℤ) (ws : List ℤ) (t : ℤ) :
    count p (w :: ws) t = count p ws t + count p ws ((t - w) % p) := by
  rw [count_cons]
  congr 1
  apply count_congr
  simp

/-- Counts require at most m+1 binary digits for m input positions. -/
theorem count_le_pow_two (p : ℕ) (ws : List ℤ) (t : ℤ) :
    count p ws t ≤ 2 ^ ws.length := by
  induction ws generalizing t with
  | nil => simp [count]; split <;> omega
  | cons w ws ih =>
      have h₁ := ih t
      have h₂ := ih (t - w)
      simp only [count, List.length_cons, Nat.pow_succ]
      omega

/-- The recurrence counts all entries in the ordered solution list exactly. -/
theorem solutions_length (p : ℕ) (ws : List ℤ) (t : ℤ) :
    (solutions p ws t).length = count p ws t := by
  induction ws generalizing t with
  | nil => simp [solutions, count]; split <;> simp
  | cons w ws ih => simp [solutions, count, ih]

/-- Shifting the target is valid for arbitrary signed weights. -/
theorem residue_shift (p : ℕ) (w s t : ℤ) :
    s % p = (t - w) % p ↔ (w + s) % p = t % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have h : s - (t - w) = w + s - t := by omega
  rw [h]

/-- Membership has the intended subset-sum semantics for signed weights. -/
theorem mem_solutions_iff (p : ℕ) (ws : List ℤ) (t : ℤ) (bs : List Bool) :
    bs ∈ solutions p ws t ↔
      bs.length = ws.length ∧ selectedSum ws bs % p = t % p := by
  induction ws generalizing t bs with
  | nil =>
      by_cases ht : t % p = 0
      · simp [solutions, selectedSum, ht]
      · simp [solutions, selectedSum, ht, Ne.symm ht]
  | cons w ws ih =>
      cases bs with
      | nil => simp [solutions]
      | cons b bs =>
          cases b
          · simp [solutions, ih, selectedSum]
          · simp [solutions, ih, selectedSum, residue_shift]

/-- No indexed subset is counted twice. Equal values at different positions
remain distinct masks. -/
theorem solutions_nodup (p : ℕ) (ws : List ℤ) (t : ℤ) :
    (solutions p ws t).Nodup := by
  induction ws generalizing t with
  | nil => by_cases ht : t % p = 0 <;> simp [solutions, ht]
  | cons w ws ih =>
      rw [solutions, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact (List.nodup_map_iff (by intro a b h; simpa using h)).mpr (ih t)
      · exact (List.nodup_map_iff (by intro a b h; simpa using h)).mpr (ih _)
      · simp [List.disjoint_left]

/-- The recursive unranking procedure agrees with the specification list. -/
theorem unrank_eq_getElem? (p : ℕ) (ws : List ℤ) (t : ℤ) (j : ℕ) :
    unrank p ws t j = (solutions p ws t)[j]? := by
  induction ws generalizing t j with
  | nil =>
      by_cases ht : t % p = 0
      · cases j <;> simp [unrank, solutions, ht]
      · simp [unrank, solutions, ht]
  | cons w ws ih =>
      simp [unrank, solutions, List.getElem?_append, solutions_length,
        List.getElem?_map, ih]

/-- Invalid ranks return failure, so unranking is total even for empty bins. -/
theorem unrank_none_iff (p : ℕ) (ws : List ℤ) (t : ℤ) (j : ℕ) :
    unrank p ws t j = none ↔ count p ws t ≤ j := by
  rw [unrank_eq_getElem?, List.getElem?_eq_none_iff, solutions_length]

/-- Every returned mask is a correctly sized subset of the target modular bin. -/
theorem unrank_sound (p : ℕ) (ws : List ℤ) (t : ℤ) (j : ℕ)
    (bs : List Bool) (h : unrank p ws t j = some bs) :
    bs.length = ws.length ∧ selectedSum ws bs % p = t % p := by
  rw [unrank_eq_getElem?, List.getElem?_eq_some_iff] at h
  obtain ⟨hj, hbs⟩ := h
  apply (mem_solutions_iff p ws t bs).mp
  exact List.mem_iff_getElem.mpr ⟨j, hj, hbs⟩

/-- Every valid indexed subset has an in-range rank. -/
theorem unrank_complete (p : ℕ) (ws : List ℤ) (t : ℤ) (bs : List Bool)
    (hlen : bs.length = ws.length) (hsum : selectedSum ws bs % p = t % p) :
    ∃ j < count p ws t, unrank p ws t j = some bs := by
  have hm := (mem_solutions_iff p ws t bs).mpr ⟨hlen, hsum⟩
  obtain ⟨j, hj, hbs⟩ := List.mem_iff_getElem.mp hm
  refine ⟨j, by simpa [solutions_length] using hj, ?_⟩
  rw [unrank_eq_getElem?, List.getElem?_eq_some_iff]
  exact ⟨hj, hbs⟩


/-- Unranking retains enough information to recover its unique original index. -/
theorem rank_unrank (p : ℕ) (ws : List ℤ) (t : ℤ) (j : ℕ)
    (bs : List Bool) (h : unrank p ws t j = some bs) :
    rank p ws t bs = some j := by
  induction ws generalizing t j bs with
  | nil =>
      simp only [unrank] at h
      split at h
      · rename_i ht
        obtain ⟨ht, hj⟩ := ht
        cases h
        simp [rank, ht, hj]
      · contradiction
  | cons w ws ih =>
      simp only [unrank] at h
      split at h
      · rename_i hj
        obtain ⟨tail, htail, hbs⟩ := Option.map_eq_some_iff.mp h
        cases hbs
        simp only [rank]
        exact ih t j tail htail
      · rename_i hj
        obtain ⟨tail, htail, hbs⟩ := Option.map_eq_some_iff.mp h
        cases hbs
        simp only [rank, ih _ _ _ htail, Option.map_some]
        change some (count p ws t + (j - count p ws t)) = some j
        congr 1
        omega

/-- Ranking accepts only correctly sized masks in the requested modular bin. -/
theorem rank_sound (p : ℕ) (ws : List ℤ) (t : ℤ) (bs : List Bool) (j : ℕ)
    (h : rank p ws t bs = some j) :
    bs.length = ws.length ∧ selectedSum ws bs % p = t % p := by
  induction ws generalizing t bs j with
  | nil =>
      cases bs with
      | nil =>
          simp only [rank] at h
          split at h
          · rename_i ht
            simp [selectedSum, ht]
          · contradiction
      | cons b bs => simp [rank] at h
  | cons w ws ih =>
      cases bs with
      | nil => simp [rank] at h
      | cons b bs =>
          cases b
          · have hi := ih t bs j h
            simpa [selectedSum] using hi
          · simp only [rank] at h
            obtain ⟨k, hk, _⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hlen, hsum⟩ := ih (t - w) bs k hk
            exact ⟨by simpa using hlen, by
              simpa [selectedSum] using (residue_shift p w (selectedSum ws bs) t).mp hsum⟩

/-- Ranking and unranking are mutual inverses on every accepted mask. -/
theorem unrank_rank (p : ℕ) (ws : List ℤ) (t : ℤ) (bs : List Bool) (j : ℕ)
    (h : rank p ws t bs = some j) :
    j < count p ws t ∧ unrank p ws t j = some bs := by
  obtain ⟨hlen, hsum⟩ := rank_sound p ws t bs j h
  obtain ⟨k, hk, hbs⟩ := unrank_complete p ws t bs hlen hsum
  have hr := rank_unrank p ws t k bs hbs
  have heq : j = k := Option.some.inj (h.symm.trans hr)
  subst k
  exact ⟨hk, hbs⟩

/-- Distinct successful ranks denote distinct indexed subsets. -/
theorem unrank_injective (p : ℕ) (ws : List ℤ) (t : ℤ) (i j : ℕ)
    (bs : List Bool) (hi : unrank p ws t i = some bs)
    (hj : unrank p ws t j = some bs) : i = j := by
  exact Option.some.inj ((rank_unrank p ws t i bs hi).symm.trans
    (rank_unrank p ws t j bs hj))

/-- The constructive interface indexes every valid mask exactly once. -/
theorem unrank_unique (p : ℕ) (ws : List ℤ) (t : ℤ) (bs : List Bool)
    (hlen : bs.length = ws.length) (hsum : selectedSum ws bs % p = t % p) :
    ∃! j, j < count p ws t ∧ unrank p ws t j = some bs := by
  obtain ⟨j, hj, hbs⟩ := unrank_complete p ws t bs hlen hsum
  refine ⟨j, ⟨hj, hbs⟩, ?_⟩
  intro k hk
  exact unrank_injective p ws t k j bs hk.2 hbs

end PESS.ModularDP
