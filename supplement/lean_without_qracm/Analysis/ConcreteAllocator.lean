import Historical.IntegerWordArena

/-! A bounded ordinary-word allocator. The live cells form a prefix of one
array. A frame writes its cells on entry and restores the previous prefix on
exit. Reads of a frame are possible only while its address is live. -/
namespace PESS.ConcreteAllocator
open IntegerWordArena

noncomputable section

structure State (n : ℕ) where
  arena : Arena n
  live : ℕ
  peak : ℕ
  live_le_peak : live ≤ peak
  peak_le_capacity : peak ≤ capacity n
  writes : ℕ

def start (n : ℕ) : State n :=
  ⟨(allocate n).1, 0, 0, le_rfl, Nat.zero_le _, (allocate n).2⟩

private def fill {n k : ℕ} (address : Fin k ↪ Address n) (data : Fin k → Word n) :
    List (Fin k) → Arena n → Arena n
  | [], arena => arena
  | i :: rest, arena => fill address data rest (IntegerWordArena.write arena (address i) (data i))

private theorem filled {n k : ℕ} (address : Fin k ↪ Address n) (data : Fin k → Word n)
    (indices : List (Fin k)) (arena : Arena n) (i : Fin k) :
    IntegerWordArena.read (fill address data indices arena) (address i) =
      if i ∈ indices then data i else IntegerWordArena.read arena (address i) := by
  induction indices generalizing arena with
  | nil => simp [fill]
  | cons j rest ih =>
    rw [fill, ih]
    by_cases inside : i ∈ rest
    · simp [inside]
    · by_cases eq : j = i
      · subst j
        simp [inside, IntegerWordArena.read_write]
      · simp [inside, eq, Ne.symm eq, IntegerWordArena.read_write]

private theorem unchanged {n k : ℕ} (address : Fin k ↪ Address n) (data : Fin k → Word n)
    (indices : List (Fin k)) (arena : Arena n) (i : Address n) (outside : ∀ j, address j ≠ i) :
    IntegerWordArena.read (fill address data indices arena) i = IntegerWordArena.read arena i := by
  induction indices generalizing arena with
  | nil => rfl
  | cons j rest ih => simp only [fill, ih, IntegerWordArena.read_write, outside j, ite_false]

namespace State
variable {n : ℕ}

def address (s : State n) (i : Fin s.live) : Address n :=
  ⟨i.val, i.isLt.trans_le (s.live_le_peak.trans s.peak_le_capacity)⟩

def read (s : State n) (i : Fin s.live) : Word n := IntegerWordArena.read s.arena (s.address i)

/-- Enter a frame of exactly `k` cells. The producer fills every newly
reachable address, including addresses reused after a previous frame. -/
def push (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n) (data : Fin k → Word n) : State n :=
  ⟨fill (segment room) data (List.finRange k) s.arena,
    s.live + k, max s.peak (s.live + k), le_max_right ..,
    max_le s.peak_le_capacity room, s.writes + k⟩

/-- Release all cells after a saved prefix. The underlying allocation and
all surviving values are unchanged. -/
def restore (s : State n) (mark : ℕ) (reached : mark ≤ s.live) : State n :=
  ⟨s.arena, mark, s.peak, reached.trans s.live_le_peak, s.peak_le_capacity, s.writes⟩

def newCell (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n) (data : Fin k → Word n)
    (i : Fin k) : Fin (s.push room data).live :=
  ⟨s.live + i.val, Nat.add_lt_add_left i.isLt _⟩

theorem read_new (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n)
    (data : Fin k → Word n) (i : Fin k) :
    (s.push room data).read (s.newCell room data i) = data i := by
  change IntegerWordArena.read (fill (segment room) data (List.finRange k) s.arena) (segment room i) = data i
  simpa only [List.mem_finRange, ite_true] using filled (segment room) data (List.finRange k) s.arena i

theorem read_old (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n)
    (data : Fin k → Word n) (i : Fin s.live) :
    (s.push room data).read (Fin.castLE (Nat.le_add_right s.live k) i) = s.read i := by
  apply unchanged
  intro j eq
  have same := congrArg Fin.val eq
  change s.live + j.val = i.val at same
  have inside := i.isLt
  omega

theorem restored_reads (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n)
    (data : Fin k → Word n) (i : Fin s.live) :
    ((s.push room data).restore s.live (Nat.le_add_right s.live k)).read i = s.read i :=
  read_old s room data i

theorem arena_size (s : State n) : s.arena.toArray.size = capacity n := s.arena.size_toArray

theorem push_peak (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n) (data : Fin k → Word n) :
    (s.push room data).peak = max s.peak (s.live + k) := rfl

theorem push_writes (s : State n) {k : ℕ} (room : s.live + k ≤ capacity n) (data : Fin k → Word n) :
    (s.push room data).writes = s.writes + k := rfl

/-- A frame may contain actual words, or zeroes for scratch that will be
filled by its owner. Values outside the frame survive reuse. -/
structure Request (n : ℕ) where
  size : ℕ
  data : Fin size → Word n

def Request.scratch (n size : ℕ) : Request n := ⟨size, fun _ => 0⟩

/-- Replay sequentially reached scopes, reusing the part of the arena above
one persistent prefix. Each frame is restored before the next request. -/
def runFrames (s : State n) : (rs : List (Request n)) →
    (∀ r ∈ rs, s.live + r.size ≤ capacity n) → State n
  | [], _ => s
  | r :: rs, fits =>
    let entered := s.push (fits r (by simp)) r.data
    let released := entered.restore s.live (Nat.le_add_right ..)
    released.runFrames rs (fun u present => fits u (List.mem_cons_of_mem _ present))

theorem scoped_live (s : State n) (rs : List (Request n)) (fits : ∀ r ∈ rs, s.live+r.size ≤ capacity n) :
    (s.runFrames rs fits).live = s.live := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [runFrames]
    exact ih _ _

theorem scoped_writes (s : State n) (rs : List (Request n)) (fits : ∀ r ∈ rs, s.live+r.size ≤ capacity n) :
    (s.runFrames rs fits).writes = s.writes + (rs.map Request.size).sum := by
  induction rs generalizing s with
  | nil => simp [runFrames]
  | cons r rs ih =>
    rw [runFrames]
    exact (ih _ _).trans (by simp [push,restore,Nat.add_assoc])

theorem scoped_peak (s : State n) (rs : List (Request n)) (fits : ∀ r ∈ rs, s.live+r.size ≤ capacity n) (b : ℕ)
    (before : s.peak ≤ b) (during : ∀ r ∈ rs, s.live+r.size ≤ b) : (s.runFrames rs fits).peak ≤ b := by
  induction rs generalizing s with
  | nil => exact before
  | cons r rs ih =>
    rw [runFrames]
    exact ih _ _ (max_le before (during r (by simp))) (fun u present => during u (List.mem_cons_of_mem _ present))

theorem scoped_read (s : State n) (rs : List (Request n)) (fits : ∀ r ∈ rs, s.live+r.size ≤ capacity n)
    (i : Fin s.live) : (s.runFrames rs fits).read (Fin.cast (scoped_live s rs fits).symm i) = s.read i := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    let entered := s.push (fits r (by simp)) r.data
    let released := entered.restore s.live (Nat.le_add_right ..)
    let next : ∀ u ∈ rs, released.live+u.size ≤ capacity n := fun u present => fits u (List.mem_cons_of_mem _ present)
    change (released.runFrames rs next).read (Fin.cast (scoped_live released rs next).symm i) = s.read i
    exact (ih released next i).trans (restored_reads s _ _ i)

end State
end
end PESS.ConcreteAllocator
