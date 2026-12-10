import Analysis.QRACMConcretePhaseWork
import Analysis.QRACMConcreteWidthWork
import PESS.NumericSamplerResources

/-! Measured search counters. The initial Hadamards, iteration ticket,
diffusion, tagged predicate, and terminal measurement are all charged. -/
namespace PESS.QRACMConcreteSearchWork

open TableWordProgram SearchExecution QuantumSourceCircuit
open QRACMConcretePhaseWork

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

abbrev Xbits (X : Type) [Fintype X] := NativeSearchReflection.bits X

def events (X : Type) [Fintype X] [Nonempty X] {w n m : ℕ} [NeZero w]
    (p : Program w n m) (out : Fin m × Fin w) (cap j : ℕ) : ℕ :=
  QRACMNativeRanks.events cap + (NativeHadamard.circuit (Xbits X)).eventCost.card +
    j*(TableWordPhaseResources.taggedNativeEvents p out+NativeSearchReflection.reflectionEvents X)+Xbits X

def bits (X : Type) [Fintype X] {w n m : ℕ} [NeZero w]
    (p : Program w n m) (out : Fin m × Fin w) (cap : ℕ) : ℕ :=
  max (FiniteAbelianUniformExecution.bits cap)
    (max (TableWordPhaseResources.taggedActiveBits p out) (NativeSearchReflection.activeBits X))

def perRound (n w S : ℕ) : ℕ := eventBound n w S+(150*(w+3)+30)

def searchOverhead (w L : ℕ) : ℕ := QRACMNativeRanks.eventBound L+2*(w+2)

def searchBits (n w S L : ℕ) : ℕ := max (FiniteAbelianUniformExecution.bitBound L)
  (max (bitBound n w S) (16*(w+3)+4))

private theorem index_fits (X : Type) [Fintype X] [Nonempty X] (w : ℕ)
    (fits : searchDimension X≤2^w) : Xbits X≤w+2 := by
  have h := QuantumSourceCircuit.indexBits_dimension (Fintype.card X)
  have i : indexBits (Fintype.card X)≤w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    rwa [h]
  exact Nat.add_le_add_right i 2

/-- The measured search executes at most the cap many native iterations.
The selected rank can be assumed fixed for a worst-path bound. -/
theorem search_cost (X : Type) [Fintype X] [Nonempty X] {w n m : ℕ} [NeZero w]
    (p : Program w n m) (out : Fin m × Fin w) (cap j S L : ℕ)
    (steps : p.steps≤S) (fit : searchDimension X≤2^w) (ticket : indexBits cap≤L) (rounds : j≤cap) :
    events X p out cap j≤searchOverhead w L+cap*perRound n w S ∧
      bits X p out cap≤searchBits n w S L ∧
      j*TableWordPhaseResources.tableReads p out≤cap*(4*S) := by
  have phase := tagged_work p out S steps
  have wb : NativeSearchReflection.bits X≤w+2 := index_fits X w fit
  have rc : NativeSearchReflection.reflectionEvents X≤150*(w+3)+30 := by
    apply (NativeSearchReflection.reflectionEvents_bound X).trans
    omega
  have rb : NativeSearchReflection.activeBits X≤16*(w+3)+4 := by
    apply (NativeSearchReflection.activeBits_bound X).trans
    omega
  have ticketCost := QRACMNativeRanks.bounds cap L ticket
  have it := Nat.mul_le_mul rounds (Nat.add_le_add phase.1 rc)
  have hr : j*(TableWordPhaseResources.taggedNativeEvents p out+NativeSearchReflection.reflectionEvents X)
      ≤cap*perRound n w S := it
  refine ⟨?_,?_,Nat.mul_le_mul rounds phase.2.2.1⟩
  · unfold events searchOverhead
    rw [NativeSearchReflection.preparationEvents]
    change QRACMNativeRanks.events cap+NativeSearchReflection.bits X+_+NativeSearchReflection.bits X≤_
    have et := ticketCost.1
    omega
  · unfold bits searchBits
    exact max_le_max ticketCost.2 (max_le_max phase.2.1 rb)

open QRACMConcreteTable QRACMConcretePayload ResidueFamily

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)

abbrev widthBound := 80+5*C.w.size+6*ws.length+3*os.length+2*C.T.size+
  5*C.cap.size+2*(ws.sum+os.sum).size

abbrev stepsBound := 102*ws.length+52*os.length+640+52*C.w.size

private theorem shortSteps_le : shortSteps C z≤stepsBound C := by
  have h := QRACMConcreteWidthWork.bankLog C z .residue
  unfold shortSteps
  simp only [readerSteps,bank,stepsBound]
  omega

private theorem directSteps_le : directSteps C z≤stepsBound C := by
  have h := QRACMConcreteWidthWork.bankLog C z .exact
  unfold directSteps
  simp only [readerSteps,bank,stepsBound]
  omega

private theorem partnerSteps_le (sample : Finset (Input ws os)) :
    partnerSteps C z sample.card≤stepsBound C := by
  have h := QRACMConcreteWidthWork.bankLog C z .residue
  have hl := QRACMConcreteWidthWork.log2_le_size sample.card
  have hcard := Finset.card_le_univ sample
  simp only [Fintype.card_fin] at hcard
  have hs := Nat.size_le_size hcard
  change sample.card.size≤(2^(ws.length+os.length):ℕ).size at hs
  simp only [Nat.size_pow] at hs
  unfold partnerSteps
  simp only [readerSteps,bank,stepsBound]
  omega

abbrev uniformEvents (cap : ℕ) := searchOverhead (widthBound C) cap.size+cap*perRound 2 (widthBound C) (stepsBound C)

abbrev uniformBits (cap : ℕ) := searchBits 2 (widthBound C) (stepsBound C) cap.size

private theorem scale_cost (X : Type) [Fintype X] [Nonempty X] {w n m : ℕ} [NeZero w]
    (p : Program w n m) (out : Fin m × Fin w) (cap j : ℕ) (capPos : 0<cap)
    (width : w≤widthBound C) (steps : p.steps≤stepsBound C) (inputs : n≤2)
    (fit : searchDimension X≤2^w) (rounds : j≤cap) :
    events X p out cap j≤uniformEvents C cap ∧ bits X p out cap≤uniformBits C cap ∧
      j*TableWordPhaseResources.tableReads p out≤cap*(4*stepsBound C) := by
  have ticket := NumericSamplerResources.indexBits_le cap cap.size capPos (Nat.lt_size_self cap).le
  have h := search_cost X p out cap j (stepsBound C) cap.size steps fit ticket rounds
  refine ⟨h.1.trans ?_,h.2.1.trans ?_,h.2.2⟩
  · unfold uniformEvents searchOverhead perRound eventBound
    gcongr
  · unfold uniformBits searchBits bitBound
    gcongr

theorem short_cost (cap j : ℕ) (capPos : 0<cap) (rounds : j≤cap) :
    let p := (QRACMConcreteShortPhase.code C z).code
    let out := QRACMConcreteShortPhase.selected C z
    events (Address C) p out cap j≤uniformEvents C cap ∧
      bits (Address C) p out cap≤uniformBits C cap ∧
      j*TableWordPhaseResources.tableReads p out≤cap*(4*stepsBound C) := by
  have early := QRACMConcreteReaderWord.steps C z .residue
    QRACMConcreteShortPhase.targetReg QRACMConcreteShortPhase.addrReg
  have sp : (QRACMConcreteShortPhase.code C z).code.steps≤shortSteps C z := by
    simp only [QRACMConcreteShortPhase.code,Program.steps_append,QRACMConcreteShortPhase.gate,Program.steps]
    exact Nat.add_le_add_right early 4
  exact scale_cost C (Address C) _ _ cap j capPos (QRACMConcreteWidthWork.word_width C z .residue)
    (sp.trans (shortSteps_le C z)) le_rfl (QRACMConcreteShortPhase.padded_addr_fits C z) rounds

theorem direct_cost (cap j : ℕ) (capPos : 0<cap) (rounds : j≤cap) :
    let p := (QRACMConcreteDirectPhase.code C z).code
    let out := QRACMConcreteDirectPhase.selected C z
    let X := QRACMConcreteDirectPrefix.Domain C
    events X p out cap j≤uniformEvents C cap ∧ bits X p out cap≤uniformBits C cap ∧
      j*TableWordPhaseResources.tableReads p out≤cap*(4*stepsBound C) := by
  have h := (QRACMConcreteDirectPhase.resources C z).1
  have b : (QRACMConcreteDirectPhase.code C z).code.steps≤directSteps C z := by
    simp only [directSteps,readerSteps,bank]
    omega
  exact scale_cost C (QRACMConcreteDirectPrefix.Domain C) _ _ cap j capPos
    (QRACMConcreteWidthWork.word_width C z .exact) (b.trans (directSteps_le C z)) (by decide)
    (QRACMConcreteDirectPrefix.padded_fits C z) rounds

theorem partner_cost (sample : Finset (Input ws os)) (cap j : ℕ) (capPos : 0<cap) (rounds : j≤cap) :
    let p := (QRACMConcretePartnerPhase.code C z sample).code
    let out := QRACMConcretePartnerPhase.selected C z sample
    events (Address C) p out cap j≤uniformEvents C cap ∧
      bits (Address C) p out cap≤uniformBits C cap ∧
      j*TableWordPhaseResources.tableReads p out≤cap*(4*stepsBound C) := by
  have h := (QRACMConcretePartnerPhase.resources C z sample).1
  have b : (QRACMConcretePartnerPhase.code C z sample).code.steps≤partnerSteps C z sample.card := by
    simp only [partnerSteps,readerSteps,bank]
    omega
  exact scale_cost C (Address C) _ _ cap j capPos (QRACMConcreteWidthWork.word_width C z .residue)
    (b.trans (partnerSteps_le C z sample)) le_rfl (QRACMConcreteShortPhase.padded_addr_fits C z) rounds

end
end PESS.QRACMConcreteSearchWork
