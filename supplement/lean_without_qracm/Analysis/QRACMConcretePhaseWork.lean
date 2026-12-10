import Analysis.QRACMConcreteDirectPhase
import Analysis.QRACMConcretePartnerPhase
import PESS.TableWordPhaseResources

/-! Native counters for a concrete fixed-table Grover predicate. The
outer iteration and table-construction counters are independent. -/
namespace PESS.QRACMConcretePhaseWork

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteShortPhase ResidueFamily
open TableWordProgram TableWordPhaseResources

set_option maxHeartbeats 1500000

noncomputable section

abbrev eventBound (n w steps : ℕ) := 4000*(n+steps+1)*(w+1)^2*(steps+1)+393
abbrev bitBound (n w steps : ℕ) := 200*(n+steps+1)*(w+1)^2*(steps+1)+54

theorem tagged_work {w n m : ℕ} [NeZero w] (p : Program w n m)
    (out : Fin m × Fin w) (steps : ℕ) (fits : p.steps≤steps) :
    TableWordPhaseResources.taggedNativeEvents p out≤eventBound n w steps ∧
      TableWordPhaseResources.taggedActiveBits p out≤bitBound n w steps ∧
      TableWordPhaseResources.tableReads p out≤4*steps ∧
      TableWordQuantum.retainedRecords p (TableWordPhase.outputs out)=2*p.capturedRecords := by
  have registers : m+1≤n+steps+1 := by rw [p.registers_eq]; omega
  refine ⟨?_,?_,(tableReads_bound p out).trans (Nat.mul_le_mul_left _ fits),
    TableWordQuantum.retainedRecords_eq ..⟩
  · apply (taggedNativeEvents_bound p out).trans
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ registers)) (Nat.add_le_add_right fits 1)
  · apply (taggedActiveBits_bound p out).trans
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ registers)) (Nat.add_le_add_right fits 1)

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)

abbrev bank (kind : Mode) := (searchBank C z kind).entries.keys.length
abbrev records (kind : Mode) := C.labels+(3*(2*ws.length+os.length)+2)*
  (2*CorrectionAccess.modulus ws z.1.1.val+1)+bank C z kind*((bank C z kind).log2+2)+1
abbrev readerSteps (kind : Mode) := 44*ws.length+22*os.length+72+26*((bank C z kind).log2+1)

def shortSteps := readerSteps C z .residue+4

/-- The actual per-iteration predicate accounts for native gates, active
qubits, captured records, and four table reads per word operation at most. -/
theorem short_work :
    let p := (QRACMConcreteShortPhase.code C z).code
    let out := QRACMConcreteShortPhase.selected C z
    let W := w C z
    let S := shortSteps C z
    taggedNativeEvents p out≤eventBound 2 W S ∧
      taggedActiveBits p out≤bitBound 2 W S ∧ tableReads p out≤4*S ∧
      TableWordQuantum.retainedRecords p (TableWordPhase.outputs out)=2*records C z .residue := by
  have rs := QRACMConcreteReaderWord.steps C z .residue targetReg addrReg
  have h : (QRACMConcreteShortPhase.code C z).code.steps≤shortSteps C z := by
    change _≤readerSteps C z .residue+4
    simp only [QRACMConcreteShortPhase.code,Program.steps_append,QRACMConcreteShortPhase.gate,Program.steps]
    exact Nat.add_le_add_right rs 4
  have result := tagged_work _ (QRACMConcreteShortPhase.selected C z) (shortSteps C z) h
  have h' : (QRACMConcreteShortPhase.code C z).code.capturedRecords=records C z .residue := by
    simp only [QRACMConcreteShortPhase.code,Program.capturedRecords_append,QRACMConcreteShortPhase.gate,
      Program.capturedRecords,Op.capturedRecords,Nat.add_zero,QRACMConcreteReaderWord.records]
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.trans (congrArg (2*·) h')⟩

def directSteps := readerSteps C z .exact+7*(ws.length+os.length)+10

def partnerSteps (s : ℕ) := readerSteps C z .residue+26*(s.log2+1)+21

theorem direct_work :
    let p := (QRACMConcreteDirectPhase.code C z).code
    let out := QRACMConcreteDirectPhase.selected C z
    let W := QRACMConcreteDirectPrefix.w C z
    let S := directSteps C z
    taggedNativeEvents p out≤eventBound 1 W S ∧
      taggedActiveBits p out≤bitBound 1 W S ∧ tableReads p out≤4*S ∧
      TableWordQuantum.retainedRecords p (TableWordPhase.outputs out)=2*records C z .exact := by
  have work := QRACMConcreteDirectPhase.resources C z
  have bounds : (QRACMConcreteDirectPhase.code C z).code.steps≤directSteps C z := by
    change _≤44*ws.length+22*os.length+72+26*((bank C z .exact).log2+1)+7*(ws.length+os.length)+10
    simp only [bank]
    have h := work.1
    omega
  have counters := tagged_work _ (QRACMConcreteDirectPhase.selected C z) (directSteps C z) bounds
  exact ⟨counters.1,counters.2.1,counters.2.2.1,counters.2.2.2.trans (congrArg (2*·) work.2)⟩

theorem partner_work (sample : Finset (Input ws os)) :
    let p := (QRACMConcretePartnerPhase.code C z sample).code
    let out := QRACMConcretePartnerPhase.selected C z sample
    let S := partnerSteps C z sample.card
    taggedNativeEvents p out≤eventBound 2 (w C z) S ∧
      taggedActiveBits p out≤bitBound 2 (w C z) S ∧ tableReads p out≤4*S ∧
      TableWordQuantum.retainedRecords p (TableWordPhase.outputs out)=
        2*(records C z .residue+(sample.card*(sample.card.log2+2)+1)) := by
  have work := QRACMConcretePartnerPhase.resources C z sample
  have bounds : (QRACMConcretePartnerPhase.code C z sample).code.steps≤partnerSteps C z sample.card := by
    change _≤44*ws.length+22*os.length+72+26*((bank C z .residue).log2+1)+26*(sample.card.log2+1)+21
    simp only [bank]
    have h := work.1
    omega
  have counters := tagged_work _ (QRACMConcretePartnerPhase.selected C z sample)
    (partnerSteps C z sample.card) bounds
  exact ⟨counters.1,counters.2.1,counters.2.2.1,counters.2.2.2.trans (congrArg (2*·) work.2)⟩

end
end PESS.QRACMConcretePhaseWork
