import Analysis.QRACMPhysicalCore

/-! The inverse selector relabeling on the clean frequency column is
a single controlled flip between selector computation and uncomputation.
The gate may address any three distinct wires of the joint register. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open BooleanCompiler PaperWindowHalves

variable {w : ℕ} (a b t : Fin w) (hab : a≠b) (hat : a≠t) (hbt : b≠t)

def flipWord : List (Gate w) :=
  [.toffoli (wire a) (wire b) (wire t) (wire_ne hab) (wire_ne hat) (wire_ne hbt)]

theorem flip_events : (nativeProgram (flipWord a b t hab hat hbt)).eventCost.card = 1 :=
  nativeProgram_events _

variable (q : ℕ) [NeZero q] (n p : ℕ) (l r : List ℕ)
local notation "v₀" => wordSelectorWidth (q:=q) n p l r
local notation "sel₀" => PaperWindowCompare.choose (wordDigits (q:=q) p l) (wordDigits p r)

def selected (k : ZMod q) : Bool :=
  ((selectorProgram v₀).eval (selectorInput v₀ (wordDigits p l k) (wordDigits p r k) k.val) 16).getLsbD 0

theorem selected_eq (small : q ≤ 2^n) (k : ZMod q) :
    selected q n p l r k = sel₀ k := by
  have H := wordSelectorProgram_correct n p small l r k
  dsimp only at H
  unfold selected
  rw [H]
  have hb (v : Bool) : (booleanWord v₀ v).getLsbD 0 = v := by
    cases v <;> simp [booleanWord,NeZero.pos v₀]
  exact hb _

theorem reset_gate (small : q ≤ 2^n) (k : ZMod q) (x : BooleanCompiler.State w)
    (hx : read b x = selected q n p l r k) :
    let y := stepList (flipWord a b t hab hat hbt) x
    ((read t y,k),read a y) = (reset sel₀).symm ((read t x,k),read a x) ∧
      ∀ i, i≠t → read i y = read i x := by
  intro y
  have H (i : Fin w) : read i y = if i=t then read i x ^^ (read a x && read b x) else read i x :=
    read_toffoli a b t i x
  refine ⟨?_,fun i h => (H i).trans (ite_eq_right h)⟩
  rw [H t,H a,ite_eq_right hat,ite_eq_left rfl,hx,selected_eq q n p l r small]
  change ((_,_),_) = resetBasis sel₀ _
  unfold resetBasis
  cases read t x <;> cases read a x <;> cases sel₀ k <;> rfl

def resetEvents :=
  let lf := (PaperWindowFactorsNative.circuit p (fun _ : Fin l.length => 2) (residueWeights (q:=q) l)).eventCost.card
  let rf := (PaperWindowFactorsNative.circuit p (fun _ : Fin r.length => 2) (residueWeights (q:=q) r)).eventCost.card
  2*(lf+rf+(selectorCircuit v₀).eventCost.card)+1

theorem reset_events (small : q ≤ 2^n) (acc s B prec : ℕ) :
    resetEvents q n p l r ≤ spectralStageEvents l r n acc p s B prec small true + 1 := by
  unfold resetEvents spectralStageEvents
  dsimp only
  omega

end
end PESS.QRACMPhysicalBudget
