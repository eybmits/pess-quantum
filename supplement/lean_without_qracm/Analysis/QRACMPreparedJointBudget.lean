import Analysis.QRACMPreparedCoefficientAngleCost
import Analysis.QRACMPreparedFactorMux
import Analysis.QRACMPreparedTrialWord
import Analysis.QRACMPreparedArmWord
import Analysis.QRACMPreparedTicketPhase
import Analysis.QRACMPreparedUniformExecution

/-! Native counters for the compiled padded recovery and angle stages. The
record allocation and the shared-register wiring have separate counters. -/
namespace PESS.QRACMPrepared

open QuantumAlg WindowCappedPivot WindowCappedTables WindowCappedHalves WindowCappedCoverage
open DenseAlgorithmTape SearchExecution PivotAccess
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

attribute [local irreducible] nativePreparedFactorMux nativeCoefficientLoadEvents selectorCircuit
  PaperWindowFactorsNative.circuit forwardPhaseEvents

variable {q : ℕ} [NeZero q]

private def halfReadOutputs (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    let w := halfMarkerWidth ws d q z
    let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
    Fin (ws.length+1) → Fin D.out × Fin w :=
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let hw := halfMarkerWidth_ranges ws d q z
  fun j => Fin.cases (D.ok,⟨0,Nat.zero_lt_of_lt hw.width⟩)
    (fun bit => (D.word,Fin.castLE hw.mask.le bit)) j

/-- Read the flag together with every original mask bit from the literal
native/QRACM validator. -/
def halfReadCost (ws : List ℕ) (d : ℕ) (z : Settings ws d) : ℕ × ℕ :=
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let out := halfReadOutputs (q:=q) ws d z
  (TableWordQuantum.nativeEvents D.code out,TableWordQuantum.tableReads D.code out)

omit [NeZero q] in
theorem halfReadCost_bound (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    let w := halfMarkerWidth ws d q z
    let H := halfMarkerStepBound ws d z
    let cost := halfReadCost (q:=q) ws d z
    cost.1 ≤ 2000*(H+5)*(w+1)^2*(H+1)+2*(ws.length+1) ∧ cost.2≤2*H := by
  intro w H C
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let out := halfReadOutputs (q:=q) ws d z
  have h : D.code.steps≤H := halfMarkerCode_steps ws d z (0:Fin 4) 1 2 3
  have ho : D.out+1≤H+5 := by rw [D.code.registers_eq]; omega
  change TableWordQuantum.nativeEvents D.code out ≤ _ ∧ TableWordQuantum.tableReads D.code out ≤ _
  refine ⟨(TableWordQuantum.nativeEvents_polynomial _ _).trans (by gcongr),?_⟩
  rw [TableWordQuantum.tableReads_eq]
  exact Nat.mul_le_mul_left 2 ((TableWordProgram.compile_tableReads D.code).trans h)

variable (left right : List ℕ) (dl dr t copies b : ℕ)

private def tapeReadCost (seeds : Tape (Seeds left right dl dr) t) : ℕ × ℕ :=
  let read := fun i : Fin t => (halfReadCost (q:=q) left dl (select seeds i).1,
    halfReadCost (q:=q) right dr (select seeds i).2)
  (∑ i, ((read i).1.1 + (read i).2.1),∑ i, ((read i).1.2 + (read i).2.2))

omit [NeZero q] in
/-- The arithmetic and QRACM counters of the tape marker and ticket
reflection, and of the complete original-word readback and copy. -/
def recoveryStageCosts [NeZero b] (seeds : Tape (Seeds left right dl dr) t) : ℕ × ℕ :=
  let A := TapeAddress (q:=q) left right dl dr t
  let m := tapedHalfMarkerCosts (q:=q) left right dl dr t seeds
  let full := tapeReadCost (q:=q) left right dl dr t seeds
  let diffuse := ∑ k : Fin (searchCap A), nativeTicketDiffuseEvents A (nativeTicketWidth A) k.val
  let choose := (nativeFirstTrialWord (w:=b) (trialRefs copies)).eventCost.card
  (2*copies*(searchCap A*m.2.1+diffuse) + 2*copies*full.1 + choose,
    2*copies*(searchCap A*m.1+full.2))

private theorem tapeReadCost_bound (seeds : Tape (Seeds left right dl dr) t) (h w : ℕ)
    (hl : ∀ i, halfMarkerStepBound left dl (select seeds i).1 ≤ h)
    (hr : ∀ i, halfMarkerStepBound right dr (select seeds i).2 ≤ h)
    (wl : ∀ i, halfMarkerWidth left dl q (select seeds i).1 ≤ w)
    (wr : ∀ i, halfMarkerWidth right dr q (select seeds i).2 ≤ w) :
    let C := tapeReadCost (q:=q) left right dl dr t seeds
    C.1 ≤ t*(4000*(h+5)*(w+1)^2*(h+1)+2*(left.length+right.length+2)) ∧ C.2≤4*t*h := by
  have arm (ws : List ℕ) (d : ℕ) (z : Settings ws d)
      (sh : halfMarkerStepBound ws d z ≤ h) (sw : halfMarkerWidth ws d q z ≤ w) :
      (halfReadCost (q:=q) ws d z).1 ≤ 2000*(h+5)*(w+1)^2*(h+1)+2*(ws.length+1) ∧
        (halfReadCost (q:=q) ws d z).2≤2*h := by
    obtain ⟨he,hr⟩ := halfReadCost_bound (q:=q) ws d z
    exact ⟨he.trans (by gcongr),hr.trans (by gcongr)⟩
  have L (i : Fin t) := arm left dl (select seeds i).1 (hl i) (wl i)
  have R (i : Fin t) := arm right dr (select seeds i).2 (hr i) (wr i)
  dsimp only [tapeReadCost]
  constructor
  · calc
      _ ≤ ∑ _ : Fin t, ((2000*(h+5)*(w+1)^2*(h+1)+2*(left.length+1)) +
          (2000*(h+5)*(w+1)^2*(h+1)+2*(right.length+1))) :=
        Finset.sum_le_sum (fun i _ => Nat.add_le_add (L i).1 (R i).1)
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,Fintype.card_fin]
        ring
  · calc
      _ ≤ ∑ _ : Fin t, (2*h+2*h) := Finset.sum_le_sum (fun i _ => Nat.add_le_add (L i).2 (R i).2)
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,Fintype.card_fin]
        ring

/-- The arithmetic and QRACM factors multiply the number of scheduled
padded Grover steps and the number of word readback copies. -/
theorem recoveryStageCosts_bound [NeZero b] (seeds : Tape (Seeds left right dl dr) t) (h w : ℕ)
    (hl : ∀ i, halfMarkerStepBound left dl (select seeds i).1 ≤ h)
    (hr : ∀ i, halfMarkerStepBound right dr (select seeds i).2 ≤ h)
    (wl : ∀ i, halfMarkerWidth left dl q (select seeds i).1 ≤ w)
    (wr : ∀ i, halfMarkerWidth right dr q (select seeds i).2 ≤ w) :
    let A := TapeAddress (q:=q) left right dl dr t
    let C := recoveryStageCosts (q:=q) left right dl dr t copies b seeds
    let diffuse := 2*NativeSearchReflection.bits A + 252000*(nativeTicketWidth A+1)^2+5
    let marker := 2*t*(4000*(h+5)*(w+1)^2*(h+1)+393)
    let read := t*(4000*(h+5)*(w+1)^2*(h+1)+2*(left.length+right.length+2))
    C.1 ≤ 2*copies*searchCap A*(marker+diffuse) + 2*copies*read +
      (12*((copies+copies)*b+1+copies*(3*b))+2*b) ∧ C.2≤2*copies*(searchCap A*(8*t*h)+4*t*h) := by
  intro A C diffuse marker read
  obtain ⟨hmR,hmE,_⟩ := tapedHalfMarkerCosts_bound (q:=q) left right dl dr t seeds h w hl hr wl wr
  obtain ⟨hrE,hrR⟩ := tapeReadCost_bound (q:=q) left right dl dr t seeds h w hl hr wl wr
  have HD : (∑ k : Fin (searchCap A), nativeTicketDiffuseEvents A (nativeTicketWidth A) k.val) ≤
      searchCap A*diffuse := by
    calc
      _ ≤ ∑ _ : Fin (searchCap A), diffuse := Finset.sum_le_sum
        (fun i _ => nativeTicketDiffuseEvents_bound A (nativeTicketWidth A) i.val)
      _ = _ := by simp
  have choose := nativeFirstTrialWord_events (w:=b) (trialRefs copies)
  have len : (trialRefs copies).length=copies := by simp [trialRefs]
  rw [len] at choose
  dsimp only [C,recoveryStageCosts]
  constructor
  · calc
      _ ≤ 2*copies*(searchCap A*marker + searchCap A*diffuse) + 2*copies*read +
          (12*((copies+copies)*b+1+copies*(3*b))+2*b) := by gcongr
      _ = _ := by ring
  · gcongr

/-- Add native uniform initialization and phase, the compiled factor
products, the exact selector and mux, and the six angle arithmetic calls.
Both factor/selector/mux directions are charged. -/
def spectralStageEvents (n accuracy p s B r : ℕ) (hq : q≤2^n) (inverse : Bool) : ℕ :=
  let multiplexWidth := coefficientAngleWidth q p s r left right
  let selectionWidth := wordSelectorWidth (q:=q) n p left right
  let lf := (PaperWindowFactorsNative.circuit p (fun _ : Fin left.length => 2) (residueWeights (q:=q) left)).eventCost.card
  let rf := (PaperWindowFactorsNative.circuit p (fun _ : Fin right.length => 2) (residueWeights (q:=q) right)).eventCost.card
  let selector := (selectorCircuit selectionWidth).eventCost.card
  let mux := (nativePreparedFactorMux multiplexWidth q p left right).eventCost.card
  FiniteAbelianUniformExecution.cost q inverse + forwardPhaseEvents n accuracy hq +
    2*(lf+rf+selector+mux) + nativeCoefficientLoadEvents (q:=q) p s B r left right

def spectralStageEventBound (n accuracy p s r : ℕ) : ℕ :=
  let w := coefficientAngleWidth q p s r left right
  let v := wordSelectorWidth (q:=q) n p left right
  let factor := fun ws : List ℕ => 12*PaperWindowFactorsNative.sizeBound (q:=q) p (fun _ : Fin ws.length => 2) +
    4*numeratorWidth (q:=q) p ws
  FiniteAbelianUniformExecution.gateBound n + forwardPhaseEventBound n accuracy +
    2*(factor left+factor right+(12*(5*v+1+516*(v+1)^2)+2)+(12*(w*7+1+473*(w+1)^2)+8*w)) +
    (6*(12*(4*w+1+559*(w+1)^2*(2*r^2+32*r+55))+2*QuantumAngleEncoding.width r)+24*(r+5)+3)

theorem spectralStageEvents_bound (n accuracy p s B r : ℕ) (hq : q≤2^n) (inverse : Bool) :
    spectralStageEvents (q:=q) left right n accuracy p s B r hq inverse ≤
      spectralStageEventBound (q:=q) left right n accuracy p s r := by
  let w := coefficientAngleWidth q p s r left right
  let v := wordSelectorWidth (q:=q) n p left right
  have uniform := (FiniteAbelianUniformExecution.costs q inverse).1
  have unifB : FiniteAbelianUniformExecution.gateBound (QuantumSourceCircuit.indexBits q)≤
      FiniteAbelianUniformExecution.gateBound n := by
    have hb := NumericSamplerResources.indexBits_le q n (NeZero.pos q) hq
    unfold FiniteAbelianUniformExecution.gateBound
    gcongr
  have lf := (PaperWindowFactorsNative.resources p (fun _ : Fin left.length => 2)
    (residueWeights (q:=q) left)).1
  have rf := (PaperWindowFactorsNative.resources p (fun _ : Fin right.length => 2)
    (residueWeights (q:=q) right)).1
  have mux := nativePreparedFactorMux_events w q p left right
  have phase := forwardPhaseEvents_bound n accuracy hq
  have load := nativeCoefficientLoadEvents_bound (q:=q) p s B r left right
  have selectCost : (selectorCircuit v).eventCost.card ≤ 12*(5*v+1+516*(v+1)^2)+2 := by
    have H := WordArithmeticNative.native_event_bound (selectorProgram v) (selectorOutput v)
    have steps : (selectorProgram v).steps=12 := rfl
    rw [steps] at H
    unfold selectorCircuit
    calc
      _ ≤ 12*(5*v+1+43*(v+1)^2*12)+2*1 := H
      _ = _ := by ring
  unfold spectralStageEvents spectralStageEventBound
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (uniform.trans unifB) phase)
      (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lf rf) selectCost) mux))) load

end
end PESS.QRACMPrepared
