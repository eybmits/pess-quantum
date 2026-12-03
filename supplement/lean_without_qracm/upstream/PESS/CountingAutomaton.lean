module
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Executable counting and unranking for bounded-bit automata

The state space is `Fin q`. A step consumes one bit and either updates the
state or rejects. Terminal acceptance is an explicit Boolean predicate.
`compile` computes every suffix-count row as an eager array-backed `Vector`;
`unrankFrom` uses those fixed rows. Enumeration is a proof specification only:
the compiled unranking procedure never builds the language list.

This file verifies exact functional correctness and the number/size of table
entries. It does not supply a reversible circuit or a bit-cost theorem, nor
identify an arbitrary supplied automaton with the PESS digit-bound automaton.
-/

namespace PESS.CountingAutomaton

abbrev Step (q : ℕ) := Fin q → Bool → Option (Fin q)
abbrev Row (q : ℕ) := Vector ℕ q

def branchValue (f : Fin q → ℕ) : Option (Fin q) → ℕ
  | none => 0
  | some s => f s

def branchWords (f : Fin q → List (List Bool)) : Option (Fin q) → List (List Bool)
  | none => []
  | some s => f s

/-- Complete language in lexicographic order, used only as a specification. -/
def words (accept : Fin q → Bool) : List (Step q) → Fin q → List (List Bool)
  | [], s => if accept s then [[]] else []
  | t :: ts, s =>
      (branchWords (words accept ts) (t s false)).map (false :: ·) ++
      (branchWords (words accept ts) (t s true)).map (true :: ·)

/-- Mathematical recurrence for the exact number of accepting suffixes. -/
def count (accept : Fin q → Bool) : List (Step q) → Fin q → ℕ
  | [], s => if accept s then 1 else 0
  | t :: ts, s =>
      branchValue (count accept ts) (t s false) +
      branchValue (count accept ts) (t s true)

def nextRow (t : Step q) (next : Row q) : Row q :=
  Vector.ofFn fun s =>
    branchValue (fun v => next[v]) (t s false) +
    branchValue (fun v => next[v]) (t s true)

/-- First component is the current row; second contains successive suffix rows. -/
def compile (accept : Fin q → Bool) : List (Step q) → Row q × List (Row q)
  | [] => (Vector.ofFn (fun s => if accept s then 1 else 0), [])
  | t :: ts =>
      let c := compile accept ts
      (nextRow t c.1, c.1 :: c.2)

/-- Actual lookup-driven unranking; malformed row lists fail safely. -/
def unrankFrom (accept : Fin q → Bool) :
    List (Step q) → List (Row q) → Fin q → ℕ → Option (List Bool)
  | [], _, s, z => if accept s && z == 0 then some [] else none
  | _ :: _, [], _, _ => none
  | t :: ts, next :: rows, s, z =>
      let left := branchValue (fun v => next[v]) (t s false)
      if z < left then
        match t s false with
        | none => none
        | some v => (unrankFrom accept ts rows v z).map (false :: ·)
      else
        match t s true with
        | none => none
        | some v => (unrankFrom accept ts rows v (z - left)).map (true :: ·)

/-- Compile once and then unrank one index. Repeated queries reuse `compile`. -/
def unrank (accept : Fin q → Bool) (ts : List (Step q)) (s : Fin q) (z : ℕ) :
    Option (List Bool) := unrankFrom accept ts (compile accept ts).2 s z

theorem count_eq_length (accept : Fin q → Bool) (ts : List (Step q)) (s : Fin q) :
    count accept ts s = (words accept ts s).length := by
  induction ts generalizing s with
  | nil => simp [count, words]; split <;> simp_all
  | cons t ts ih =>
    simp only [count, words, List.length_append, List.length_map]
    cases h0 : t s false <;> cases h1 : t s true <;> simp [branchValue, branchWords, ih]

theorem compile_correct (accept : Fin q → Bool) (ts : List (Step q)) (s : Fin q) :
    (compile accept ts).1[s] = count accept ts s := by
  induction ts generalizing s with
  | nil => simp [compile, count]
  | cons t ts ih =>
    simp only [compile, nextRow, count]
    cases h0 : t s false <;> cases h1 : t s true <;> simp [branchValue, ih, h0, h1]

theorem compile_rows (accept : Fin q → Bool) (ts : List (Step q)) :
    (compile accept ts).2.length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [compile] using congrArg Nat.succ ih

theorem compiled_entries (accept : Fin q → Bool) (ts : List (Step q)) :
    q + ((compile accept ts).2.map fun row => row.size).sum = (ts.length + 1) * q := by
  simp [compile_rows]
  ring

theorem count_le_pow (accept : Fin q → Bool) (ts : List (Step q)) (s : Fin q) :
    count accept ts s ≤ 2 ^ ts.length := by
  induction ts generalizing s with
  | nil => simp [count]; split <;> simp_all
  | cons t ts ih =>
    have hb : ∀ v : Option (Fin q), branchValue (count accept ts) v ≤ 2 ^ ts.length := by
      intro v
      cases v with
      | none => simp [branchValue]
      | some v => exact ih v
    simpa [count, List.length_cons, pow_succ, Nat.mul_two] using
      Nat.add_le_add (hb (t s false)) (hb (t s true))

theorem unrankFrom_correct (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (z : ℕ) :
    unrankFrom accept ts (compile accept ts).2 s z = (words accept ts s)[z]? := by
  induction ts generalizing s z with
  | nil =>
    simp only [unrankFrom, words]
    cases ha : accept s <;> cases z <;> simp
  | cons t ts ih =>
    simp only [compile, unrankFrom, words, List.getElem?_append, List.length_map,
      List.getElem?_map]
    have hleft : branchValue (fun v => (compile accept ts).1[v]) (t s false) =
        (branchWords (words accept ts) (t s false)).length := by
      cases h0 : t s false with
      | none => rfl
      | some v =>
        exact (compile_correct accept ts v).trans (count_eq_length accept ts v)
    rw [hleft]
    split_ifs with hz
    · cases h0 : t s false with
      | none => simp [h0, branchWords] at hz
      | some v => simp [branchWords, ih]
    · cases h1 : t s true <;> simp [branchWords, ih]

theorem unrank_correct (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (z : ℕ) :
    unrank accept ts s z = (words accept ts s)[z]? :=
  unrankFrom_correct accept ts s z

theorem unrank_eq_none_iff (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (z : ℕ) :
    unrank accept ts s z = none ↔ count accept ts s ≤ z := by
  rw [unrank_correct, List.getElem?_eq_none_iff, count_eq_length]

/-- Every output of the actual table procedure is an accepting word. -/
theorem unrank_sound (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (z : ℕ) (w : List Bool)
    (h : unrank accept ts s z = some w) : w ∈ words accept ts s := by
  rw [unrank_correct] at h
  exact List.mem_of_getElem? h

/-- Every accepting word occurs at an index in the advertised table count. -/
theorem unrank_complete (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (w : List Bool) (hw : w ∈ words accept ts s) :
    ∃ z < count accept ts s, unrank accept ts s z = some w := by
  obtain ⟨z, hz⟩ := List.mem_iff_getElem?.mp hw
  refine ⟨z, ?_, ?_⟩
  · rw [count_eq_length]
    exact List.getElem?_eq_some_iff.mp hz |>.1
  · simpa [unrank_correct] using hz

/-- Execute a bit word, rejecting any length mismatch or forbidden transition. -/
def accepts (accept : Fin q → Bool) : List (Step q) → Fin q → List Bool → Bool
  | [], s, [] => accept s
  | [], _, _ :: _ => false
  | _ :: _, _, [] => false
  | t :: ts, s, b :: bs =>
      match t s b with
      | none => false
      | some v => accepts accept ts v bs

theorem mem_words_iff_accepts (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (w : List Bool) :
    w ∈ words accept ts s ↔ accepts accept ts s w = true := by
  induction ts generalizing s w with
  | nil => cases w <;> cases h : accept s <;> simp [words, accepts, h]
  | cons t ts ih =>
    cases w with
    | nil =>
      cases h0 : t s false <;> cases h1 : t s true <;>
        simp [words, branchWords, h0, h1, accepts]
    | cons b bs =>
      cases b <;> cases h0 : t s false <;> cases h1 : t s true <;>
        simp [words, branchWords, h0, h1, accepts, ih]

theorem words_nodup (accept : Fin q → Bool) (ts : List (Step q)) (s : Fin q) :
    (words accept ts s).Nodup := by
  induction ts generalizing s with
  | nil => cases h : accept s <;> simp [words, h]
  | cons t ts ih =>
    have hb : ∀ v : Option (Fin q), (branchWords (words accept ts) v).Nodup := by
      intro v
      cases v with
      | none => simp [branchWords]
      | some v => exact ih v
    simp only [words, List.nodup_append]
    refine ⟨(hb _).map (fun _ _ h => List.cons.inj h |>.2),
      (hb _).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hbb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hbb
    simp

/-- No two valid ranks decode to the same accepting word. -/
theorem unrank_injective (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (i j : ℕ) (hi : i < count accept ts s)
    (h : unrank accept ts s i = unrank accept ts s j) : i = j := by
  rw [unrank_correct, unrank_correct] at h
  exact (List.Nodup.getElem?_inj (by simpa [count_eq_length] using hi)
    (words_nodup accept ts s)).mp h

/-- The table-based decoder gives a bijection between valid ranks and accepted words. -/
theorem unrank_bijection (accept : Fin q → Bool) (ts : List (Step q))
    (s : Fin q) (w : List Bool) :
    accepts accept ts s w = true ↔
      ∃! z : ℕ, z < count accept ts s ∧ unrank accept ts s z = some w := by
  constructor
  · intro h
    obtain ⟨z, hz, heq⟩ := unrank_complete accept ts s w
      ((mem_words_iff_accepts accept ts s w).mpr h)
    refine ⟨z, ⟨hz, heq⟩, ?_⟩
    intro y hy
    exact unrank_injective accept ts s y z hy.1 (hy.2.trans heq.symm)
  · rintro ⟨z, hz, _⟩
    exact (mem_words_iff_accepts accept ts s w).mp
      (unrank_sound accept ts s z w hz.2)

/-- Every suffix row fits the same uniform exponential count bound. -/
theorem all_rows_bounded (accept : Fin q → Bool) (ts : List (Step q)) :
    ∀ row ∈ (compile accept ts).1 :: (compile accept ts).2,
      ∀ s : Fin q, row[s] ≤ 2 ^ ts.length := by
  induction ts with
  | nil =>
    intro row hr s
    simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst row
    simp
    split <;> simp_all
  | cons t ts ih =>
    intro row hr s
    simp only [compile, List.mem_cons] at hr
    rcases hr with rfl | htail
    · exact (compile_correct accept (t :: ts) s).le.trans (count_le_pow accept (t :: ts) s)
    · exact (ih row (by simpa using htail) s).trans (Nat.pow_le_pow_right (by omega) (by simp))

end PESS.CountingAutomaton
