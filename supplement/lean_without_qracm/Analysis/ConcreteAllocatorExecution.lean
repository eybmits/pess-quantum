import Analysis.ConcreteAllocatorDense
import Analysis.ConcreteAllocatorDenseFinish
import Analysis.ConcreteAllocatorRetained
import Analysis.ConcreteAllocatorMeasured
import Analysis.ConcreteAllocatorMeasuredCandidate
import Historical.IntegerFairMain

/-! Alternative ordinary dictionary interpretations on the same fair-bit
and measurement histories as the original solver. -/
namespace PESS.ConcreteAllocatorExecution
open IntegerWordArena IntegerHeadlineBudget IntegerPhaseMemory IntegerRunResources
open CountingEncoding CorrectionAccess DenseBin PaperBirthday ConcreteAllocatorTrie
open IntegerDenseRun IntegerHeadlineDense
open Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

private theorem row_one_le (h : ℕ) (rows : List Row) (row : Row) (mem : row ∈ rows) :
    storedWords h row+2 ≤ (rows.map (fun x => storedWords h x+2)).sum := by
  induction rows with
  | nil => simp at mem
  | cons first tail ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · simp
    · exact (ih inTail).trans (Nat.le_add_left ..)

private def denseTerminal {n : ℕ} {whole ws os : List ℕ} (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (join : ws++os=whole)
    (len : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (within : ws.length ≤ 2*budgetBits n) (d : ℕ) (rad : d=radius ws.length)
    (hd : d≤ws.length) (ok : PESSProof.Dictionary.balancedTest ws d=none)
    (e : (ConcreteDictionary.make ws os d hd ok).flatPlan.History (draws n whole)) (packed : Bool) :
    Option (IntegerDenseRun.Pair whole.length) × ℕ := by
  subst whole d
  let C := ConcreteDictionary.make ws os (radius ws.length) hd ok
  let z : C.Settings := e.1.1
  let p := z.1.1.val
  letI : NeZero (modulus ws p) := C.modulusNe z.1
  letI : NeZero (modulus [] p) := C.emptyNe z.1
  let arm : Arm n (ws++os) := ⟨ws,os,rfl,within,hd,ok,e⟩
  have cap := ConcreteAllocatorDense.arm_room arm len bits retained
  have cells : ConcreteAllocatorCounters.cells (digits ws os p) ≤ ConcreteAllocatorDense.armCells arm := by
    apply (ConcreteAllocatorCounters.cells_le_layout _).trans
    unfold ConcreteAllocatorDense.armCells denseLayout
    dsimp only [arm,p,z,C]
    omega
  have room := (Nat.add_le_add_left cells state.live).trans cap
  have width := ConcreteAllocatorCounters.decoder_width (p:=p) n ws os (by simpa only [List.length_append] using len)
  let baseCharge := dictionaryOps C z e.1.2 e.2.1 e.2.2+(ordinaryFinish (ws++os) C e).2
  if packed then
    let rows := ConcreteAllocatorDenseFinish.bankRows C e
    let tab := build ws os p z.2.val (radius ws.length) C.w z.1.2
    have shape : bankWords rows = ConcreteAllocatorRetained.trieCells tab := by
      simp only [rows,ConcreteAllocatorDenseFinish.bankRows_spec,bankWords,ConcreteAllocatorRetained.trieCells,List.map_map]
      rfl
    have combined := ConcreteAllocatorRetained.dense_fits (live:=state.live) arm len bits retained
    have packedRoom : state.live+bankWords rows+ConcreteAllocatorCounters.cells (digits ws os p)+
        4*(decorate (ws++os) (ConcreteAllocatorDenseFinish.ordinaryCandidates C e)).1.length ≤ capacity n := by
      rw [shape]
      dsimp only [arm,p,z,C,tab,ConcreteAllocatorDenseFinish.ordinaryCandidates] at combined ⊢
      omega
    have widths : ConcreteAllocatorDenseFinish.BankSetup C e n := by
      intro row present
      have rowCap : storedWords ws.length row ≤ capacity n := by
        have one := row_one_le ws.length rows row present
        have total : (rows.map (fun x => storedWords ws.length x+2)).sum = retainedTable ws.length tab := by
          simp only [rows,ConcreteAllocatorDenseFinish.bankRows_spec,retainedTable,List.map_map]
          rfl
        rw [total] at one
        have counted : retainedTable ws.length tab ≤ ConcreteAllocatorDense.armCells arm := by
          unfold ConcreteAllocatorDense.armCells denseLayout
          dsimp only [arm,p,z,C,tab]
          omega
        omega
      have sumWidth : ws.sum.size ≤ maxLen n :=
        (Nat.size_le_size (by rw [List.sum_append]; exact Nat.le_add_right ..)).trans bits
      rw [ConcreteAllocatorDenseFinish.bankRows_ofFn] at present
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
      exact row_widths ws z.2.val _ rowCap sumWidth
    exact (ConcreteAllocatorDenseFinish.finishBankPacked C e (ws++os) state rfl len bits packedRoom widths width,baseCharge)
  else exact (ConcreteAllocatorDenseFinish.finish C e (ws++os) state room width,baseCharge)

private theorem denseTerminal_eq {n : ℕ} {whole ws os : List ℕ} (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (join : ws++os=whole)
    (len : whole.length ≤ maxLen n) (bits : whole.sum.size ≤ maxLen n)
    (within : ws.length ≤ 2*budgetBits n) (d : ℕ) (rad : d=radius ws.length)
    (hd : d≤ws.length) (ok : PESSProof.Dictionary.balancedTest ws d=none)
    (e : (ConcreteDictionary.make ws os d hd ok).flatPlan.History (draws n whole)) (packed : Bool) :
    let C := ConcreteDictionary.make ws os d hd ok
    denseTerminal state retained join len bits within d rad hd ok e packed =
      ((ordinaryFinish whole C e).1, dictionaryOps C e.1.1 e.1.2 e.2.1 e.2.2+(ordinaryFinish whole C e).2) := by
  subst whole d
  cases packed <;>
    simp [denseTerminal,ConcreteAllocatorDenseFinish.finish_eq,ConcreteAllocatorDenseFinish.finishBankPacked_eq]

private def denseInterpret (n : ℕ) (ws : List ℕ) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) (packed : Bool) :
    IntegerDenseFairExecution.Interpret n ws := by
  intro pass h
  obtain ⟨i,e⟩ := h
  have hi : i.val≤ws.length := (Nat.le_of_lt_succ i.isLt).trans (min_le_left ..)
  have size : (ws.take i.val).length=i.val := by simp [List.length_take,Nat.min_eq_left hi]
  have within : (ws.take i.val).length≤2*budgetBits n := size.le.trans
    ((Nat.le_of_lt_succ i.isLt).trans (min_le_right ..))
  exact denseTerminal state retained (List.take_append_drop i.val ws) len bits within (radii n ws i)
    (by simp only [radii,size]) (valid n ws i) (pass i) e packed

private theorem denseInterpret_eq (n : ℕ) (ws : List ℕ) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) (packed : Bool) :
    denseInterpret n ws state retained len bits packed = measuredTrial n ws := by
  funext pass h
  obtain ⟨i,e⟩ := h
  simp only [denseInterpret, measuredTrial]
  exact denseTerminal_eq state retained (List.take_append_drop i.val ws) len bits _
    (radii n ws i) _ (valid n ws i) (pass i) e packed

/-- The fair-bit schedule calls the arena decoder on every reached dense
terminal. The equality identifies its answer law and resource allowance
with those of the original counted schedule. -/
def denseRun (n : ℕ) (ws : List ℕ) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) (packed : Bool := false) :=
  IntegerDenseFairExecution.runWith n ws (denseInterpret n ws state retained len bits packed)

theorem denseRun_eq (n : ℕ) (ws : List ℕ) (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n) (packed : Bool := false) :
    denseRun n ws state retained len bits packed = IntegerDenseFairExecution.run n ws := by
  rw [denseRun, denseInterpret_eq]
  rfl

open IntegerMeasuredSchedule IntegerMeasuredFairExecution ConcreteAllocatorMeasuredRecovery
open IntegerMeasuredJoint SmallSchedule

private theorem low_room (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q) :
    TicketRoom ws os state := by
  intro z
  have cap := ConcreteAllocatorMeasured.frame_room ws os (NeZero.pos q) fits len split small red z retained
  let p := z.1.1.val
  let prime := pr ws (d ws) p z.1.1.property
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  have cells : ConcreteAllocatorCounters.cells (digits ws os p) ≤ ConcreteAllocatorMeasured.frameCells ws os q z := by
    apply (ConcreteAllocatorCounters.cells_le_layout _).trans
    unfold ConcreteAllocatorMeasured.frameCells lowLayout
    dsimp only [p]
    omega
  rw [←ConcreteAllocatorCounters.cells_eq (digits ws os z.1.1.val)]
  exact (Nat.add_le_add_left cells state.live).trans cap

private theorem measured_width {n q : ℕ} (ws os : List ℕ)
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n) (red : ∀ x∈ws++os,x<q) :
    ws.sum.size ≤ maxLen n := by
  have listBound (xs : List ℕ) (within : ∀ x∈xs,x≤q) : xs.sum≤xs.length*q := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := within x (by simp)
      have rest := ih (fun y hy => within y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have left : ws.length≤n := (Nat.le_add_right ws.length os.length).trans (by simpa only [List.length_append] using len)
  have qsize : q≤2^n := fits.le.trans (Nat.pow_le_pow_right (by decide) len)
  have cap := (listBound ws (fun x hx => (red x (List.mem_append.mpr (Or.inl hx))).le)).trans
    (Nat.mul_le_mul (left.trans (show n≤2^n from Nat.lt_two_pow_self.le)) qsize)
  rw [←pow_add] at cap
  have width := (Nat.size_le_size cap).trans_eq Nat.size_pow
  unfold maxLen
  omega

open ConcreteAllocatorTrie in
private theorem low_bank_room (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q) :
    BankAdmission ws os state := by
  intro z p w prime
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  let rows := bankRows ws p (d ws) w z.1.2
  let tab := IntegerRunResources.build ws os p 1 (d ws) w z.1.2
  have shape : bankWords rows = ConcreteAllocatorRetained.trieCells tab := by
    simp only [rows,bankWords,bankRows,primary_eq (os:=os),ConcreteAllocatorRetained.trieCells,List.map_map]
    rfl
  have size := ConcreteAllocatorRetained.measured_fits ws os (NeZero.pos q) fits len split small red z retained
  constructor
  · change state.live+bankWords rows+ConcreteAllocatorCounters.cells (digits ws os p) ≤ capacity n
    rw [shape,add_right_comm]
    exact size
  · intro row present
    have room := ConcreteAllocatorMeasured.frame_room ws os (NeZero.pos q) fits len split small red z retained
    have rowCap : storedWords ws.length row ≤ capacity n := by
      have one := row_one_le ws.length rows row present
      have total : (rows.map (fun x => storedWords ws.length x+2)).sum=retainedTable ws.length tab := by
        simp only [rows,bankRows,primary_eq (os:=os),retainedTable,List.map_map]
        rfl
      rw [total] at one
      have counted : retainedTable ws.length tab ≤ ConcreteAllocatorMeasured.frameCells ws os q z := by
        unfold ConcreteAllocatorMeasured.frameCells lowLayout
        dsimp only [tab,p,w,IntegerMeasuredJoint.d]
        omega
      omega
    simp only [bankRows,primaryRows,ConcreteAllocatorPrimaryMemory.pivotBins_eq,Array.toList_ofFn,List.map_ofFn,Function.comp_def] at present
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
    exact row_widths ws 1 _ rowCap (measured_width ws os fits len red)

private def lowInterpret (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (packed : Bool) : IntegerMeasuredFairExecution.Interpret ws os q :=
  have dims : ws.length+os.length ≤ maxLen n := by rw [←List.length_append]; unfold maxLen; omega
  if packed then ConcreteAllocatorMeasuredRecovery.candidateBank ws os q state
    (low_bank_room n ws os q state retained fits len split small red) dims
  else ConcreteAllocatorMeasuredRecovery.candidate ws os q state
    (low_room n ws os q state retained fits len split small red) dims

/-- The low-excess fair-bit schedule uses the arena for both reached
recoveries of every actual measurement and ticket result. -/
def lowRun (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : d ws≤ws.length) (B : ℕ) (packed : Bool := false) :=
  lowExec ws os q hd B (lowInterpret n ws os q state retained fits len split small red packed)

theorem lowRun_eq (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q] (state : ConcreteAllocator.State n)
    (retained : state.live ≤ preprocessingCells n) (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : d ws≤ws.length) (B : ℕ) (packed : Bool := false) :
    lowRun n ws os q state retained fits len split small red hd B packed = lowExec ws os q hd B := by
  unfold lowRun
  congr 1
  funext h
  cases packed
  · exact ConcreteAllocatorMeasuredRecovery.candidate_eq ..
  · exact ConcreteAllocatorMeasuredRecovery.candidateBank_eq ..

end
end PESS.ConcreteAllocatorExecution
