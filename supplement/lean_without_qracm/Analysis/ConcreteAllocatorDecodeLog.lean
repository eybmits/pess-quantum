import Analysis.ConcreteAllocatorTransient

/-! Address-by-address accounting before filtering failed decodes.
Each suspended visit owns an address cursor, a continuation, an option
tag and an optional result pointer. Successful mask payloads already
belong to the terminal layout. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open IntegerRunResources IntegerPhaseMemory IntegerHeadlineBudget PivotAccess
open IntegerWordArena IntegerMeasuredScan IntegerHeadlineLifts PaperBirthday
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

variable {A B : Type}

def journal (decode : A → Option B) (xs : List A) : List (A × Option B) :=
  xs.map (fun x => (x,decode x))

def visitWords (xs : List A) := 4*xs.length

theorem journal_exact (decode : A → Option B) (xs : List A) :
    (journal decode xs).map Prod.fst = xs ∧
    (journal decode xs).filterMap Prod.snd = xs.filterMap decode ∧
    (journal decode xs).length*4 = visitWords xs := by
  simp [journal,List.filterMap_map,Function.comp_def,visitWords,Nat.mul_comm]

theorem journal_counts (decode : A → Option B) (xs : List A) :
    4*((xs.filter (fun x => (decode x).isNone)).length+(xs.filterMap decode).length) =
      visitWords xs := by
  unfold visitWords
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : decode x <;> simp [h] <;> omega

theorem dense_decodes {k : ℕ} (f : A → Option B) (t : (Fin k → A) × (Fin k → A)) :
    let xs := List.ofFn t.1 ++ List.ofFn t.2
    (journal f xs).filterMap Prod.snd = decodedTapes f t ∧ visitWords xs = 4*(2*k) := by
  intro xs
  exact ⟨(journal_exact f xs).2.1,by simp [xs,visitWords,two_mul]⟩

def denseVisits {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :=
  visitWords (List.ofFn arm.history.2.1 ++ List.ofFn arm.history.2.2)

theorem dense_visits_le {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :
    denseVisits arm ≤ 4*ConcreteAllocatorDense.armCells arm := by
  unfold denseVisits visitWords
  rw [List.length_append,List.length_ofFn,List.length_ofFn]
  apply Nat.mul_le_mul_left
  unfold ConcreteAllocatorDense.armCells denseLayout
  dsimp only
  omega

def measuredVisits (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :=
  let d := radius ws.length
  let w := SmallSchedule.w ws d
  visitWords (visits (lifts q z.2 ((ws.sum+os.sum)/q)) (4000*w) (correctionCap d os.length w))

theorem measured_visits_le (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :
    measuredVisits ws os q z ≤ ConcreteAllocatorMeasured.frameCells ws os q z := by
  unfold measuredVisits visitWords ConcreteAllocatorMeasured.frameCells lowLayout measuredCells
  dsimp only [IntegerMeasuredJoint.d]
  omega

/-- Transient path copies and failed visits can all coexist with both
the packed bank and the sort journal. -/
def denseLive {n : ℕ} {weights : List ℕ} (arm : Arm n weights) :=
  denseJournalCells arm+denseBankStaging arm+densePaths arm+denseVisits arm

theorem dense_live_le {n : ℕ} {weights : List ℕ} (arm : Arm n weights)
    (len : weights.length ≤ maxLen n) (bits : weights.sum.size ≤ maxLen n) :
    denseLive arm ≤ 90*capacity n+12 := by
  have H := dense_journal_cells_bound arm len bits
  have T := dense_bank_staging_le arm
  have P := dense_paths_le arm
  have V := dense_visits_le arm
  have C := ConcreteAllocatorDense.arm_room (live:=0) arm len bits (Nat.zero_le _)
  unfold denseLive
  omega

def measuredLive (n : ℕ) (ws os : List ℕ) (q : ℕ) (z : IntegerMeasuredSchedule.Record ws) :=
  measuredPrimaryWords n ws os q z +
    2*(measuredBankStaging ws z+measuredPaths ws z+measuredVisits ws os q z)

theorem measured_live_le {n q : ℕ} (ws os : List ℕ) (hq : 0<q)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀ x∈ws++os, x<q) (z : IntegerMeasuredSchedule.Record ws) :
    measuredLive n ws os q z ≤ 52*capacity n+12 := by
  have H := measured_primary_peak ws os hq fits len split small red z
  have T := measured_bank_staging_le ws os q z
  have P := measured_paths_le ws os q z
  have V := measured_visits_le ws os q z
  have C := ConcreteAllocatorMeasured.frame_room (live:=0) ws os hq fits len split small red z (Nat.zero_le _)
  unfold measuredLive
  omega

end
end PESS.ConcreteAllocatorTrackedWorkspace
