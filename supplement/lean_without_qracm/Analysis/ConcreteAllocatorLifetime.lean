import Analysis.ConcreteAllocatorDense
import Analysis.ConcreteAllocatorMeasured

/-! A charged write pays for each newly-live word. This relates allocator
peaks to counted operations without assuming a cap on individual scopes. -/
namespace PESS.ConcreteAllocator.State
open IntegerWordArena

private theorem size_le_sum {n : ℕ} (rs : List (Request n)) (r : Request n) (mem : r∈rs) :
    r.size ≤ (rs.map Request.size).sum := by
  induction rs with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · simp [Nat.le_add_right]
    · exact (ih inTail).trans (Nat.le_add_left ..)

/-- The measured peak of any executed sequence of scopes is paid by the
starting word writes and the writes in its reached frames. -/
theorem scoped_peak_paid {n : ℕ} (s : State n) (paid : s.peak≤s.writes) (rs : List (Request n))
    (fits : ∀ r ∈ rs, s.live+r.size≤capacity n) :
    (s.runFrames rs fits).peak ≤ (s.runFrames rs fits).writes := by
  rw [scoped_writes]
  apply scoped_peak _ _ _
  · exact paid.trans (Nat.le_add_right ..)
  · intro r reached
    exact Nat.add_le_add (s.live_le_peak.trans paid) (size_le_sum rs r reached)

end PESS.ConcreteAllocator.State
