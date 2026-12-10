import Analysis.ConcreteAllocatorTrackedWorkspace

/-! A peak summary calculated from the dictionary scopes that were reached
on one dense or measured history. Empty scopes leave only their arena. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open ConcreteAllocatorRAM IntegerWordArena IntegerPhaseMemory IntegerRunResources
open HybridExecution IntegerHeadlineBudget IntegerHeadlineThreshold Polynomial
set_option maxHeartbeats 55000

noncomputable section

private theorem peak_le {A : Type*} (xs : List A) (cells : A → ℕ) {base limit : ℕ}
    (initial : base ≤ limit) (each : ∀ x∈xs, cells x ≤ limit) :
    xs.foldl (fun high x => max high (cells x)) base ≤ limit := by
  induction xs generalizing base with
  | nil => exact initial
  | cons x xs ih =>
    apply ih
    · exact max_le initial (each x (by simp))
    · exact fun y hy => each y (List.mem_cons_of_mem _ hy)

/-- Allow the largest possible live set of the logged primary and merge
calls at the selected terminal. Includes the source and both copies of
the sort indices, with no release assumed within this scope. -/
def denseJournalCells {n : ℕ} {weights : List ℕ} (arm : Arm n weights) : ℕ :=
  densePrimaryWords arm+60*sortNodes byKey (denseRaw arm)+7*(denseRaw arm).length+6

theorem dense_journal_cells_bound {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n) :
    denseJournalCells arm ≤ 69*capacity n+12 := by
  have work := ConcreteAllocatorDense.arm_room arm len bits (Nat.zero_le _)
  have pay := dense_primary_peak arm len bits
  have raw : sortNodes byKey (denseRaw arm)+3*(denseRaw arm).length ≤ ConcreteAllocatorDense.armCells arm := by
    unfold ConcreteAllocatorDense.armCells denseLayout
    dsimp only [denseRaw,ConcreteAllocatorDenseFinish.ordinaryCandidates]
    omega
  unfold denseJournalCells
  omega

private theorem dense_control_room (n : ℕ) (ws : List ℕ)
    (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) :
    timeoutKey n ws+4*shortCells n ws ≤ capacity n := by
  let S := 2^budgetBits n
  let F := 4*shortFactor (maxLen n)
  have timeout := timeout_one n ws len bits
  have short := Nat.mul_le_mul_left 4 (short_cells_bound n ws (maxLen n) len bits)
  have extend (x : ℕ) : x ≤ (n+1)*x := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have room : timeoutFactor n+F ≤ fullStoragePolynomial.eval n := by
    unfold fullStoragePolynomial
    simp only [Polynomial.eval_add,storage_eval]
    have a := extend (timeoutFactor n)
    have b := extend F
    change _ ≤ preprocessingCells n+(n+1)*F+_+(n+1)*timeoutFactor n+_+_+_
    omega
  calc
    _ ≤ (timeoutFactor n+F)*S := by
      rw [Nat.add_mul]
      exact Nat.add_le_add timeout (short.trans_eq (Nat.mul_assoc ..).symm)
    _ ≤ capacity n := Nat.mul_le_mul_right S room

def denseJournalPeak (n : ℕ) (ws : List ℕ) (h : (IntegerDenseFairExecution.run n ws).History) : ℕ :=
  timeoutKey n ws+4*shortCells n ws+
    (ConcreteAllocatorDense.arms n ws h).foldl (fun live arm => max live (denseJournalCells arm)) (capacity n)

theorem dense_journal_peak (n : ℕ) (ws : List ℕ) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n)
    (h : (IntegerDenseFairExecution.run n ws).History) : denseJournalPeak n ws h ≤ 70*capacity n+12 := by
  have body : (ConcreteAllocatorDense.arms n ws h).foldl
      (fun live arm => max live (denseJournalCells arm)) (capacity n) ≤ 69*capacity n+12 := by
    apply peak_le
    · omega
    · intro arm _
      exact dense_journal_cells_bound arm len bits
  have control := dense_control_room n ws len bits
  unfold denseJournalPeak
  omega

private theorem measured_control_room (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length) :
    measuredSlots n q ws os hd (fun _ _ => none)+4*shortCells n (ws++os) ≤ capacity n := by
  let S := 2^budgetBits n
  let F := 4*shortFactor (maxLen n)
  let G := 32*IntegerMeasuredFair.coinPolynomial.eval n+measuredFactor n
  have paid := measured_slots_bound n q ws os hd (NeZero.pos q) fits len split small red (fun _ _ => none)
  have sumWidth := (IntegerSmallResources.padded_dimensions n q (ws++os) len fits red).2
  have padded : (ws++os).sum ≤ (PaddedDense.padded (ws++os) q).sum := by simp [PaddedDense.padded]
  have short := Nat.mul_le_mul_left 4 (short_cells_bound n (ws++os) (maxLen n)
    (len.trans (by unfold maxLen; omega)) ((Nat.size_le_size padded).trans sumWidth))
  have room : G+F ≤ fullStoragePolynomial.eval n := by
    unfold fullStoragePolynomial
    simp only [Polynomial.eval_add,storage_eval]
    dsimp only [F,G]
    omega
  calc
    _ ≤ (G+F)*S := by
      rw [Nat.add_mul]
      exact Nat.add_le_add paid (short.trans_eq (Nat.mul_assoc ..).symm)
    _ ≤ capacity n := Nat.mul_le_mul_right S room

def measuredJournalPeak (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length)
    (h : (IntegerMeasuredFairExecution.lowExec ws os q hd (2^block n (ws++os).length)).History) : ℕ :=
  measuredSlots n q ws os hd (fun _ _ => none)+4*shortCells n (ws++os)+
    (ConcreteAllocatorMeasured.lowReads ws os q hd (2^block n (ws++os).length) h).foldl
      (fun live z => max live (measuredPrimaryWords n ws os q z)) (capacity n)

theorem measured_journal_peak (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length)
    (h : (IntegerMeasuredFairExecution.lowExec ws os q hd (2^block n (ws++os).length)).History) :
    measuredJournalPeak n ws os q hd h ≤ 17*capacity n+12 := by
  have body : (ConcreteAllocatorMeasured.lowReads ws os q hd (2^block n (ws++os).length) h).foldl
      (fun live z => max live (measuredPrimaryWords n ws os q z)) (capacity n) ≤ 16*capacity n+12 := by
    apply peak_le
    · omega
    · intro z _
      exact measured_primary_peak ws os (NeZero.pos q) fits len split small red z
  have control := measured_control_room n ws os q fits len split small red hd
  unfold measuredJournalPeak
  omega

/-- Attach the observed dictionary peak without changing the execution's
state transitions, random history, work, or coherent-resource fields. -/
def recordPeak {A : Type} (E : Execution A) (peak : E.History → ℕ) : Execution A :=
  ⟨E.flow,fun h => {E.usage h with retainedRecords := peak h}⟩

theorem recordPeak_work {A : Type} (E : Execution A) (peak : E.History → ℕ) :
    ∀ h : E.History, ((recordPeak E peak).usage h).work = (E.usage h).work :=
  fun _ => rfl

theorem recordPeak_output {A : Type} [Fintype A] [DecidableEq A] (E : Execution A) (peak : E.History → ℕ) :
    (recordPeak E peak).output = E.output := rfl

/-- Transport the old scheduler's reached-scope journal to the packed
scheduler. The two have the same finite history space. -/
def fromSameHistory {A : Type} {E F : Execution A} (identical : E = F) (peak : F.History → ℕ) (h : E.History) : ℕ :=
  peak (cast (congrArg (fun G : Execution A => G.History) identical) h)

def recordedDense (n : ℕ) (ws : List ℕ)
    (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) :=
  recordPeak (ConcreteAllocatorExecution.denseRun n ws state retained len bits true)
    (fromSameHistory (ConcreteAllocatorExecution.denseRun_eq n ws state retained len bits true) (denseJournalPeak n ws))

theorem recorded_dense_words (n : ℕ) (ws : List ℕ)
    (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n)
    (h : (recordedDense n ws state retained len bits).History) :
    ((recordedDense n ws state retained len bits).usage h ).retainedRecords ≤ 70*capacity n+12 :=
  dense_journal_peak n ws len bits _

def recordedMeasured (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length) :=
  recordPeak (ConcreteAllocatorExecution.lowRun n ws os q state retained fits len split small red hd (2^block n (ws++os).length) true)
    (fromSameHistory (ConcreteAllocatorExecution.lowRun_eq n ws os q state retained fits len split small red hd (2^block n (ws++os).length) true)
      (measuredJournalPeak n ws os q hd))

theorem recorded_measured_words (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (state : ConcreteAllocator.State n) (retained : state.live ≤ preprocessingCells n)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : IntegerMeasuredJoint.d ws ≤ ws.length)
    (h : (recordedMeasured n ws os q state retained fits len split small red hd).History) :
    ((recordedMeasured n ws os q state retained fits len split small red hd).usage h).retainedRecords ≤ 17*capacity n+12 :=
  measured_journal_peak n ws os q fits len split small red hd _

end
end PESS.ConcreteAllocatorTrackedWorkspace
