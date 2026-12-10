import Analysis.ConcreteAllocatorMeasuredRecovery
import Historical.IntegerMeasuredFairExecution

/-! Use the arena-backed decoder both for the measured validation and for
the second recovery reached after successful validation. -/
namespace PESS.ConcreteAllocatorMeasuredRecovery
open IntegerWordArena CountingEncoding CountingDigits CorrectionAccess
open IntegerMeasuredJoint IntegerMeasuredSchedule IntegerMeasuredFairJoint SmallSchedule
open IntegerHeadlineBudget PivotAccess IntegerHeadlineRecovery IntegerRunResources
open DenseBin ConcreteAllocatorTrie
noncomputable section
open Classical

variable (ws os : List ℕ) (q : ℕ) [NeZero q] {n : ℕ} (state : ConcreteAllocator.State n)

/-- The selected counter rectangle fits above the retained words. -/
def TicketRoom : Prop := ∀ z : Record ws,
  state.live+(bitLength (digits ws os z.1.1.val)+1)*(2*modulus ws z.1.1.val) ≤ capacity n

private def recoverTicket (room : TicketRoom ws os state) (len : ws.length+os.length ≤ maxLen n)
    (h : H ws q) : Option (MaskPair × MaskPair) :=
  let z := h.2
  let p := z.1.val
  let prime := pr ws (d ws) p z.1.property
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  let w := SmallSchedule.w ws (d ws)
  h.1.bind fun r => recover ws os p (d ws) w z.2 state
    (by rw [ConcreteAllocatorCounters.cells_eq]; exact room (z,r.val))
    (ConcreteAllocatorCounters.decoder_width n ws os len)
    (correctionCap (d ws) os.length w) ((ws.sum+os.sum)/q) q r.val

private theorem recoverTicket_eq (room : TicketRoom ws os state) (len : ws.length+os.length ≤ maxLen n)
    (h : H ws q) : recoverTicket ws os q state room len h = recoverAgain ws os q h := by
  simp only [recoverTicket, recoverAgain, recover_eq]

/-- The selected measured row layout fits in the same live prefix as its
correction counters, with word widths derived outside the recovery loop. -/
def BankAdmission : Prop := ∀ z : Record ws,
  let p := z.1.1.val
  let w := SmallSchedule.w ws (d ws)
  let prime := pr ws (d ws) p z.1.1.property
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  state.live+bankWords (bankRows ws p (d ws) w z.1.2)+ConcreteAllocatorCounters.cells (digits ws os p) ≤ capacity n ∧
    BankSetup ws p (d ws) w z.1.2 n

private def recoverTicketBank (admit : BankAdmission ws os state) (len : ws.length+os.length ≤ maxLen n)
    (h : H ws q) : Option (MaskPair × MaskPair) :=
  let z := h.2
  let p := z.1.val
  let prime := pr ws (d ws) p z.1.property
  letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  let w := SmallSchedule.w ws (d ws)
  h.1.bind fun r => recoverBank ws os p (d ws) w z.2 state (admit (z,r.val)).1 (admit (z,r.val)).2
    (ConcreteAllocatorCounters.decoder_width n ws os len)
    (correctionCap (d ws) os.length w) ((ws.sum+os.sum)/q) q r.val

private theorem recoverTicketBank_eq (admit : BankAdmission ws os state) (len : ws.length+os.length ≤ maxLen n)
    (h : H ws q) : recoverTicketBank ws os q state admit len h = recoverAgain ws os q h := by
  simp only [recoverTicketBank,recoverAgain,recoverBank_eq]

private def validated (recoverer : H ws q → Option (MaskPair × MaskPair)) (h : H ws q) :
    Option (H ws q) × ℕ :=
  match h.1 with
  | none => (none,1)
  | some r =>
    let z := h.2
    let p := z.1.val
    let prime := pr ws (d ws) p z.1.property
    letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
    letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
    let keep := (recoverer h).any fun xy => decide
      (xy.1.1.length = ws.length ∧ xy.1.2.length=os.length ∧
       xy.2.1.length=ws.length ∧ xy.2.2.length=os.length ∧ xy.1≠xy.2 ∧
       residue q (fullKey ws os xy.1)=residue q (fullKey ws os xy.2))
    let w := SmallSchedule.w ws (d ws)
    (if keep then some h else none,2*IntegerMeasuredBudget.scanOps ws os p w q r.val z.2+16*(ws.length+os.length+1))

private theorem validated_eq (recoverer : H ws q → Option (MaskPair × MaskPair))
    (same : ∀ h, recoverer h = recoverAgain ws os q h) (h : H ws q) :
    validated ws os q recoverer h = IntegerMeasuredJoint.step ws os q h := by
  obtain ⟨o,z⟩ := h
  cases o with
  | none => rfl
  | some r =>
    simp only [validated,same,recoverAgain,IntegerMeasuredJoint.step,Option.bind_some]

private def candidateWith (recoverer : H ws q → Option (MaskPair × MaskPair)) (h : H ws q) :=
  next (validated ws os q recoverer h) (fun z =>
    match recoverer z with
    | none => (none,1)
    | some xy => finish ws os q xy)

private theorem candidateWith_eq (recoverer : H ws q → Option (MaskPair × MaskPair))
    (same : ∀ h, recoverer h = recoverAgain ws os q h) (h : H ws q) :
    candidateWith ws os q recoverer h = IntegerMeasuredFairJoint.candidate ws os q h := by
  simp only [candidateWith,validated_eq _ _ _ _ same,same,IntegerMeasuredFairJoint.candidate,Prod.eta]
  rfl

/-- Both dictionary lookups consume the measured ticket. The arena starts
at the same retained prefix for the second call, after the first returns. -/
def candidate (room : TicketRoom ws os state) (len : ws.length+os.length ≤ maxLen n) (h : H ws q) :=
  candidateWith ws os q (recoverTicket ws os q state room len) h

theorem candidate_eq (room : TicketRoom ws os state) (len : ws.length+os.length ≤ maxLen n) (h : H ws q) :
    candidate ws os q state room len h = IntegerMeasuredFairJoint.candidate ws os q h :=
  candidateWith_eq ws os q _ (recoverTicket_eq ws os q state room len) h

/-- The measured fair-bit callback uses the saved trie bank for both calls
that are actually reached, returning the original verified answer. -/
def candidateBank (admit : BankAdmission ws os state) (len : ws.length+os.length ≤ maxLen n) (h : H ws q) :=
  candidateWith ws os q (recoverTicketBank ws os q state admit len) h

theorem candidateBank_eq (admit : BankAdmission ws os state) (len : ws.length+os.length ≤ maxLen n) (h : H ws q) :
    candidateBank ws os q state admit len h = IntegerMeasuredFairJoint.candidate ws os q h :=
  candidateWith_eq ws os q _ (recoverTicketBank_eq ws os q state admit len) h

end
end PESS.ConcreteAllocatorMeasuredRecovery
