import Analysis.ConcreteAllocatorUnrank

/-! Build the suffix DP directly in the ordinary arena. Each new row reads
its predecessor using fixed-width addresses, while all earlier rows remain
available for subsequent rank queries. -/
namespace PESS.ConcreteAllocatorDPBuild
open ConcreteAllocator IntegerWordArena CountingAutomaton CountingResource
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

private def reference {q : ℕ} (accept : Fin q → Bool) (ts : List (Step q))
    (i : Fin (ts.length+1)) (j : Fin q) : ℕ :=
  ((compile accept ts).1 :: (compile accept ts).2).get
    ⟨i.val, by simpa only [List.length_cons,compile_rows] using i.isLt⟩ |>.get j

private theorem ref_head {q : ℕ} (accept : Fin q → Bool) (ts : List (Step q)) (j : Fin q) :
    reference accept ts 0 j = (compile accept ts).1[j] := rfl

private theorem ref_suffix {q : ℕ} (accept : Fin q → Bool) (t : Step q) (ts : List (Step q))
    (i : Fin (ts.length+1)) (j : Fin q) :
    reference accept (t::ts) i.succ j = reference accept ts i j := by
  cases i
  rfl

/-- Backward construction stores the empty suffix first. Row zero in the
original forward indexing is the last written row. -/
def address {n q : ℕ} (s arena : State n) (bits : ℕ)
    (live : arena.live = s.live+(bits+1)*q) (i : Fin (bits+1)) (j : Fin q) : Fin arena.live := by
  refine ⟨s.live+(bits-i.val)*q+j.val,?_⟩
  rw [live]
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
  rw [Nat.add_assoc, ←Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.succ_le_succ (Nat.sub_le ..))) _

structure Built {n q : ℕ} (s : State n) (accept : Fin q → Bool) (ts : List (Step q)) where
  state : State n
  live : state.live = s.live+(ts.length+1)*q
  writes : state.writes = s.writes+(ts.length+1)*q
  reads : ℕ
  read_bound : reads ≤ 2*ts.length*q
  agrees : ∀ i j, (state.read (address s state ts.length live i j)).val = reference accept ts i j
  stable : ∀ i : Fin s.live, state.read (Fin.castLE (by rw [live]; omega) i) = s.read i

private def lastValue {n q : ℕ} {s : State n} {accept : Fin q → Bool} {ts : List (Step q)}
    (prior : Built s accept ts) (j : Fin q) : ℕ :=
  (prior.state.read (address s prior.state ts.length prior.live 0 j)).val

private theorem lastValue_eq {n q : ℕ} {s : State n} {accept : Fin q → Bool} {ts : List (Step q)}
    (prior : Built s accept ts) : lastValue prior = (fun j => (compile accept ts).1[j]) := by
  funext j
  exact (prior.agrees 0 j).trans (ref_head accept ts j)

private def rowReads {q : ℕ} (t : Step q) :=
  ∑ j : Fin q, ((if (t j false).isSome then 1 else 0)+(if (t j true).isSome then 1 else 0))

private theorem row_reads_le {q : ℕ} (t : Step q) : rowReads t ≤ 2*q := by
  unfold rowReads
  calc
    _ ≤ ∑ _ : Fin q, (2 : ℕ) := Finset.sum_le_sum (fun j _ => by split <;> split <;> decide)
    _ = _ := by simp [Nat.mul_comm]

/-- Compile all suffix rows with ordinary word writes and reads. The only
reads during extension are from the preceding arena row. -/
def build {n q : ℕ} (s : State n) (accept : Fin q → Bool) :
    (ts : List (Step q)) → (s.live+(ts.length+1)*q ≤ capacity n) →
    (ts.length+1 ≤ wordBits n) → Built s accept ts
  | [], room, width => by
    have room' : s.live+q ≤ capacity n := by simpa using room
    let data (j : Fin q) : Word n :=
      encode (if accept j then 1 else 0) (by cases accept j <;> simp_all)
    let arena := s.push room' data
    have live : arena.live = s.live+([] : List (Step q)).length.succ*q := by simp [arena, State.push]
    refine ⟨arena, live, ?_, 0, Nat.zero_le _, ?_, ?_⟩
    · simp [arena, State.push_writes]
    · intro i j
      have i0 : i = 0 := by
        apply Fin.ext
        have lt : i.val < 1 := i.isLt
        change i.val = 0
        omega
      subst i
      have pointer : address s arena ([] : List (Step q)).length live 0 j = s.newCell room' data j :=
        Fin.ext (by simp [address,State.newCell])
      rw [pointer, ref_head]
      simpa [arena,data,encode_exact,compile] using congrArg Fin.val (s.read_new room' data j)
    · intro i
      exact s.read_old room' data i
  | t::ts, room, width => by
    have earlier : s.live+(ts.length+1)*q ≤ capacity n := by
      apply le_trans _ room
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      simp
    let prior := build s accept ts earlier (by have h := width; simp only [List.length_cons] at h; omega)
    have nextRoom : prior.state.live+q ≤ capacity n := by
      rw [prior.live, Nat.add_assoc, ←Nat.succ_mul]
      exact room
    let cnt (j : Fin q) := branchValue (lastValue prior) (t j false) + branchValue (lastValue prior) (t j true)
    have count_eq (j : Fin q) : cnt j = (compile accept (t::ts)).1[j] := by
      simp [cnt,lastValue_eq,compile,nextRow]
    let data (j : Fin q) : Word n := encode (cnt j) (by
      rw [count_eq,compile_correct]
      exact (counter_size (count_le_pow accept (t::ts) j)).trans width)
    let arena := prior.state.push nextRoom data
    have live : arena.live = s.live+((t::ts).length+1)*q := by
      change prior.state.live+q = _
      rw [prior.live, Nat.add_assoc, ←Nat.succ_mul]
      rfl
    refine ⟨arena, live, ?_, prior.reads+rowReads t, ?_, ?_, ?_⟩
    · change prior.state.writes+q = _
      rw [prior.writes,Nat.add_assoc,←Nat.succ_mul]
      rfl
    · calc
        _ ≤ 2*ts.length*q + 2*q := Nat.add_le_add prior.read_bound (row_reads_le t)
        _ = _ := by simp only [List.length_cons]; ring
    · intro i j
      refine Fin.cases ?_ (fun prev => ?_) i
      · have pointer : address s arena (t::ts).length live 0 j = prior.state.newCell nextRoom data j :=
          Fin.ext (by simp [address,State.newCell,prior.live,Nat.add_assoc])
        rw [pointer, ref_head]
        exact (congrArg Fin.val (prior.state.read_new nextRoom data j)).trans (count_eq j)
      · let old := address s prior.state ts.length prior.live prev j
        have pointer : address s arena (t::ts).length live prev.succ j =
            Fin.castLE (Nat.le_add_right prior.state.live q) old := by
          apply Fin.ext
          change s.live+((t::ts).length-prev.succ.val)*q+j.val = s.live+(ts.length-prev.val)*q+j.val
          simp only [List.length_cons,Fin.val_succ,Nat.add_sub_add_right]
        rw [pointer, ref_suffix]
        exact (congrArg Fin.val (prior.state.read_old nextRoom data old)).trans (prior.agrees prev j)
    · intro i
      let old := Fin.castLE (show s.live ≤ prior.state.live by rw [prior.live]; omega) i
      exact (prior.state.read_old nextRoom data old).trans (prior.stable i)

/-- The allocated table has exactly one word for every row and state. -/
theorem build_counters {n q : ℕ} (s : State n) (accept : Fin q → Bool) (ts : List (Step q))
    (room : s.live+(ts.length+1)*q ≤ capacity n) (width : ts.length+1 ≤ wordBits n) :
    let built := build s accept ts room width
    built.state.writes = s.writes+(ts.length+1)*q ∧ built.reads ≤ 2*ts.length*q ∧
      ∀ j, (built.state.read (address s built.state ts.length built.live 0 j)).val = count accept ts j := by
  let built := build s accept ts room width
  exact ⟨built.writes, built.read_bound, fun j => (built.agrees 0 j).trans ((ref_head accept ts j).trans (compile_correct accept ts j))⟩


/-- Read a counter from a row in the arena constructed by `build`. -/
def lookupBuilt {n q : ℕ} {s : State n} {accept : Fin q → Bool} {ts : List (Step q)}
    (built : Built s accept ts) (i : ℕ) (j : Fin q) : ℕ :=
  if h : i < ts.length+1 then
    (built.state.read (address s built.state ts.length built.live ⟨i,h⟩ j)).val
  else 0

/-- Use the very region built by the backward compiler to answer a rank
query. No new vector is constructed by the query. -/
def queryBuilt {n q : ℕ} {s : State n} {accept : Fin q → Bool} {ts : List (Step q)}
    (built : Built s accept ts) (start : Fin q) (rank : ℕ) :=
  ConcreteAllocatorUnrank.unrankAt accept (lookupBuilt built) ts 1 start rank

theorem query_built {n q : ℕ} {s : State n} {accept : Fin q → Bool} {ts : List (Step q)}
    (built : Built s accept ts) (start : Fin q) (rank : ℕ) :
    (queryBuilt built start rank).1 = unrank accept ts start rank ∧
      (queryBuilt built start rank).2 ≤ ts.length := by
  constructor
  · unfold queryBuilt unrank
    apply ConcreteAllocatorUnrank.unrankAt_eq
    · rw [compile_rows]
    · intro i j
      have bound : i.val < ts.length := by simpa only [compile_rows] using i.isLt
      have h : 1+i.val < ts.length+1 := by omega
      have idx : (⟨1+i.val,h⟩ : Fin (ts.length+1)) =
          (Fin.cast (compile_rows accept ts) i).succ := Fin.ext (by simp [Nat.add_comm])
      have same := congrArg (fun k : Fin (ts.length+1) =>
        (built.state.read (address s built.state ts.length built.live k j)).val) idx
      simp only [lookupBuilt, dite_eq_left h]
      apply same.trans
      have goal := built.agrees (Fin.cast (compile_rows accept ts) i).succ j
      unfold reference at goal
      exact goal
  · exact ConcreteAllocatorUnrank.unrankAt_reads accept (lookupBuilt built) ts 1 start rank


open CountingEncoding CountingDigits CorrectionRank in
/-- Compile and query the actual decoder tables through the ordinary arena.
Preparation writes one word per counter and each query traverses one row
per encoded bit with at most one ordinary read at that row. -/
theorem decoder_build_and_query {n p : ℕ} [NeZero p] (state : ConcreteAllocator.State n)
    (ds : List (List (Place p))) (room : state.live+ConcreteAllocatorCounters.cells ds ≤ capacity n)
    (width : bitLength ds+1 ≤ wordBits n) (start : Fin (2*p)) (rank : ℕ) :
    let built := build state terminal (boxSteps ds)
      (by simpa only [ConcreteAllocatorCounters.cells_eq, boxSteps_length] using room)
      (by simpa only [boxSteps_length] using width)
    built.state.writes = state.writes+ConcreteAllocatorCounters.cells ds ∧
      built.reads ≤ 2*bitLength ds*(2*p) ∧
      (queryBuilt built start rank).1 =
        (CountingCost.unrankWithCost terminal (boxSteps ds) (rows ds).1.2 start rank).1 ∧
      (queryBuilt built start rank).2 ≤ bitLength ds := by
  dsimp only
  let built := build state terminal (boxSteps ds)
    (by simpa only [ConcreteAllocatorCounters.cells_eq, boxSteps_length] using room)
    (by simpa only [boxSteps_length] using width)
  obtain ⟨answer, reads⟩ := query_built built start rank
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [boxSteps_length, ConcreteAllocatorCounters.cells_eq] using built.writes
  · simpa only [boxSteps_length] using built.read_bound
  · rw [CountingCost.unrank_output, rows, CountingCost.compile_output]
    exact answer
  · exact reads.trans_eq (boxSteps_length ds)

end
end PESS.ConcreteAllocatorDPBuild
