import Analysis.ConcreteAllocator
import Historical.IntegerMeasuredFairExecution

/-! Read the actual measured labels and residues supplied to the counted
recovery. Dictionary work is absent after a ticket timeout or empty sampler
outcome, and a successful recovery retains its own second read. -/
namespace PESS.ConcreteAllocatorMeasured
open HybridExecution IntegerMeasuredFairExecution IntegerMeasuredJoint
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape IntegerPhaseMemory IntegerHeadlineBudget
open IntegerWordArena ConcreteAllocator

noncomputable section
open Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
open Polynomial
attribute [local irreducible] fullStoragePolynomial storagePolynomial
  lowLayoutFactor measuredFactor IntegerMeasuredSchedule.polynomial IntegerMeasuredSchedule.factor
  preprocessingCells capacity budgetBits

private def native (ws os : List ℕ) (q : ℕ) [NeZero q] (B : ℕ) (hb : 0 < B) :=
  NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) (a ws os q) B hb

/-- The selected prefix, prime and label vector are taken from the actual
classical ticket result of `attemptExec`, not from a fresh draw. -/
def ticket (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length)
    (B : ℕ) (hb : 0 < B) (h : (attemptExec ws os q hd B hb).History) : Option (H ws q) :=
  (ticketExec ws q hd ((native ws os q B hb).flow.result h.1)).flow.result h.2.1

/-- Read records on the two calls actually reached by `candidate`. If the
first call fails its witness check, the second is never reached. -/
def reads (ws os : List ℕ) (q : ℕ) [NeZero q] (h : Option (H ws q)) :
    List (IntegerMeasuredSchedule.Record ws) :=
  match h with
  | none => []
  | some t => match t.1 with
    | none => []
    | some r =>
      let record : IntegerMeasuredSchedule.Record ws := (t.2,r.val)
      if (step ws os q t).1.isSome then [record, record] else [record]

def attemptReads (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length)
    (B : ℕ) (hb : 0 < B) (h : (attemptExec ws os q hd B hb).History) :=
  reads ws os q (ticket ws os q hd B hb h)

theorem reads_length (ws os : List ℕ) (q : ℕ) [NeZero q] (h : Option (H ws q)) :
    (reads ws os q h).length ≤ 2 := by
  cases h with
  | none => simp [reads]
  | some t =>
    rcases t with ⟨r,z⟩
    cases r with
    | none => simp [reads]
    | some r =>
      change (if (step ws os q ⟨some r,z⟩).1.isSome then [(z,r.val),(z,r.val)] else [(z,r.val)]).length ≤ 2
      split <;> simp

private def retryReads {A R : Type} [Fintype A] (e : Execution (Option A))
    (frame : e.History → List R) : (count : ℕ) → Tape e.History count → List R
  | 0, _ => []
  | count + 1, (first,rest) => frame first ++ match e.flow.result first with
    | some _ => []
    | none => retryReads e frame count rest

private def armReads (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length)
    (B : ℕ) (h : (armExec ws os q hd B).History) : List (IntegerMeasuredSchedule.Record ws) := by
  if hb : 0 < B then
    have t : ((attemptExec ws os q hd B hb).repeated 64).History := by
      simpa only [armExec, dite_eq_left hb] using h
    change Tape (attemptExec ws os q hd B hb).History 64 at t
    exact retryReads (attemptExec ws os q hd B hb) (attemptReads ws os q hd B hb) 64 t
  else exact []

private def scheduleReads (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length) :
    (bs : List ℕ) → (schedule ws os q hd bs).History → List (IntegerMeasuredSchedule.Record ws)
  | [], _ => []
  | b :: bs, h => by
    change (armExec ws os q hd b).History × (schedule ws os q hd bs).History at h
    let reached := armReads ws os q hd b h.1
    exact match (armExec ws os q hd b).flow.result h.1 with
      | some _ => reached
      | none => reached ++ scheduleReads ws os q hd bs h.2

/-- Every measured recovery traversed by the actual low-excess schedule,
including recoveries that completed without finding a valid witness. -/
def lowReads (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length)
    (bound : ℕ) (h : (lowExec ws os q hd bound).History) : List (IntegerMeasuredSchedule.Record ws) := by
  unfold lowExec at h
  split at h
  · exact scheduleReads ws os q hd _ h
  · exact []

open scoped BigOperators
open PivotAccess SmallSchedule CorrectionAccess CorrectionRank IntegerRunResources

/-- The live dictionary, compiled rows, candidate masks, transient key
lists and scan workspace of a reached recovery. -/
def frameCells (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) : ℕ :=
  let p := z.1.1.val
  let w := w ws (d ws)
  let prime := pr ws (d ws) p z.1.1.property
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  lowLayout ws os p w q z.2 z.1.2 +
    ∑ i, rowScratch ws (masksAt ws p (pivotCap ws.length (d ws) w) (z.1.2 i))

theorem frame_bound {n q : ℕ} (ws os : List ℕ) (hq : 0 < q)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (z : IntegerMeasuredSchedule.Record ws) :
    frameCells ws os q z ≤ (lowLayoutFactor n+3*IntegerMeasuredSchedule.factor n)*2^budgetBits n := by
  let p := z.1.1.val
  let mult := w ws (d ws)
  let prime := pr ws (d ws) p z.1.1.property
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  have main := low_layout_bound ws os hq fits len split small red z
  have tmp := (measured_row_temps ws os p mult q z.2 z.1.2).trans
    (Nat.mul_le_mul_left 3 (IntegerMeasuredSchedule.one_bound ws os hq fits len split small red z.1 z.2))
  simpa only [frameCells, Nat.add_mul, Nat.mul_assoc] using Nat.add_le_add main tmp


private theorem cap (n : ℕ) :
    preprocessingCells n+(lowLayoutFactor n+3*IntegerMeasuredSchedule.factor n)*2^budgetBits n ≤ capacity n := by
  have measured : lowLayoutFactor n ≤ measuredFactor n := by
    unfold measuredFactor
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by decide : 0<64)))
    omega
  have scan : IntegerMeasuredSchedule.factor n ≤ IntegerMeasuredSchedule.polynomial.eval n := by
    have eq : IntegerMeasuredSchedule.polynomial.eval n=(2*n+2)*64*IntegerMeasuredSchedule.factor n := by
      simp only [IntegerMeasuredSchedule.polynomial, IntegerMeasuredSchedule.factor, eval_add,
        eval_mul, eval_X, eval_pow, eval_ofNat, eval_natCast, eval_one, Nat.cast_id]
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by decide : 0<64))
  have retained : preprocessingCells n+lowLayoutFactor n ≤ storagePolynomial.eval n := by
    rw [storage_eval]
    omega
  have work : 3*IntegerMeasuredSchedule.factor n ≤ (6*IntegerMeasuredSchedule.polynomial).eval n := by
    simp only [eval_mul, eval_ofNat]
    exact (Nat.mul_le_mul_left 3 scan).trans (Nat.mul_le_mul_right _ (by decide))
  have coefficients : preprocessingCells n+(lowLayoutFactor n+3*IntegerMeasuredSchedule.factor n) ≤
      fullStoragePolynomial.eval n := by
    unfold fullStoragePolynomial
    simp only [eval_add]
    omega
  have preprocess : preprocessingCells n ≤ preprocessingCells n*2^budgetBits n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (preprocessingCells n) (Nat.one_le_pow (budgetBits n) 2 (by decide))
  exact (Nat.add_le_add_right preprocess _).trans
    (by rw [←Nat.add_mul,capacity]; exact Nat.mul_le_mul_right _ coefficients)

/-- The actual recovery frame fits above the retained preprocessing. -/
theorem frame_room {n q : ℕ} {live : ℕ} (ws os : List ℕ) (hq : 0 < q)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (z : IntegerMeasuredSchedule.Record ws)
    (retained : live ≤ preprocessingCells n) : live+frameCells ws os q z ≤ capacity n :=
  (Nat.add_le_add retained (frame_bound ws os hq fits len split small red z)).trans (cap n)

/-- A new frame is opened for each reached recovery and restored before its
successor; both calls use the actual measured data of their attempt. -/
def requests (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (hd : d ws ≤ ws.length)
    (bound : ℕ) (h : (lowExec ws os q hd bound).History) : List (State.Request n) :=
  (lowReads ws os q hd bound h).map fun z => State.Request.scratch n (frameCells ws os q z)

private theorem fixed_room (n : ℕ) : 0+preprocessingCells n ≤ capacity n := by
  rw [Nat.zero_add]
  exact (Nat.le_add_right _ _).trans (cap n)

private def setupState (n : ℕ) : State n := (start n).push (fixed_room n) (fun _ => 0)

private theorem setup_live (n : ℕ) : (setupState n).live = preprocessingCells n := by
  change 0+preprocessingCells n = preprocessingCells n
  exact Nat.zero_add _

private theorem setup_peak (n : ℕ) : (setupState n).peak = preprocessingCells n := by
  change max 0 (0+preprocessingCells n) = preprocessingCells n
  simp

private theorem setup_writes (n : ℕ) : (setupState n).writes = capacity n+preprocessingCells n := by
  change (allocate n).2+preprocessingCells n = _
  rw [allocate_writes]

variable (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (hd : d ws ≤ ws.length)
    (bound : ℕ) (h : (lowExec ws os q hd bound).History)

include fits len split small red in
private theorem requests_fit (r : State.Request n) (reached : r ∈ requests n ws os q hd bound h) :
    (setupState n).live+r.size ≤ preprocessingCells n+
      (lowLayoutFactor n+3*IntegerMeasuredSchedule.factor n)*2^budgetBits n := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp reached
  rw [setup_live]
  exact Nat.add_le_add_left (frame_bound ws os (NeZero.pos q) fits len split small red z) _

/-- The state after allocating every reached measured dictionary frame on
one real low-branch execution history. -/
def reserve : State n :=
  (setupState n).runFrames (requests n ws os q hd bound h)
    (fun r reached => (requests_fit n ws os q fits len split small red hd bound h r reached).trans (cap n))

theorem reserve_peak :
    (reserve n ws os q fits len split small red hd bound h).peak ≤ preprocessingCells n+
      (lowLayoutFactor n+3*IntegerMeasuredSchedule.factor n)*2^budgetBits n := by
  apply State.scoped_peak _ _ _ _ _ (requests_fit n ws os q fits len split small red hd bound h)
  rw [setup_peak]
  exact Nat.le_add_right _ _

theorem reserve_writes :
    (reserve n ws os q fits len split small red hd bound h).writes =
      capacity n+preprocessingCells n+((lowReads ws os q hd bound h).map (frameCells ws os q)).sum := by
  rw [reserve, State.scoped_writes]
  rw [setup_writes]
  simp [requests, State.Request.scratch, Function.comp_def]

end
end PESS.ConcreteAllocatorMeasured
