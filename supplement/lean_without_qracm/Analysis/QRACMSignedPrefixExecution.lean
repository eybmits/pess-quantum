import Analysis.QRACMModularController

/-! Signed-list entry point for the counted modular controller. Its sampler
interface is indexed by the actual prepared prefix. Decoding returns subsets
of the original input indices and charges the operations of the decoder. -/
namespace PESS.QRACMSignedPrefixExecution
open Classical HybridExecution QRACMExecutionBudget ModularOriginalMasks PaperModular
open DenseBin DenseAlgorithmLaw ModularBranchLaw FiniteAbelianPolynomial
noncomputable section
set_option maxHeartbeats 1500000

variable (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length)
local notation "m₀" => prefixLength q
local notation "prep" => (QRACMModularPrefix.prepare q a.get)
local notation "l₀" => (prep).1.1
local notation "r₀" => (prep).1.2

include hp in
theorem halves :
    (l₀).length+(r₀).length=m₀ ∧ (l₀).length≤(r₀).length ∧ (r₀).length≤(l₀).length+1 ∧
    q<2^((l₀).length+(r₀).length) ∧ 2^((l₀).length+(r₀).length)≤2*q ∧ ∀x∈l₀++r₀,x<q := by
  let ws := words q a.get
  let m := prefixLength q
  have E := (QRACMModularPrefix.prepare_spec q a.get).1
  have n : ws.length=m := words_length q a.get
  have R := reduced_prefix a.get (NeZero.pos q) hp
  have left : (ws.take (m/2)).length=m/2 := by simp [n,Nat.div_le_self]
  have right : (ws.drop (m/2)).length=m-m/2 := by simp [n]
  have len : (ws.take (m/2)).length+(ws.drop (m/2)).length=m := by rw [left,right]; omega
  have B : q<2^m ∧ 2^m≤2*q := by
    rw [←n]; exact ⟨R.2.1,R.2.2.1⟩
  rw [E]
  change (ws.take (m/2)).length+(ws.drop (m/2)).length=m ∧
    (ws.take (m/2)).length≤(ws.drop (m/2)).length ∧ (ws.drop (m/2)).length≤(ws.take (m/2)).length+1 ∧
    q<2^((ws.take (m/2)).length+(ws.drop (m/2)).length) ∧
    2^((ws.take (m/2)).length+(ws.drop (m/2)).length)≤2*q ∧ ∀x∈ws.take (m/2)++ws.drop (m/2),x<q
  rw [len,left,right,List.take_append_drop]
  exact ⟨rfl,by omega,by omega,B.1,B.2,R.2.2.2⟩

abbrev Original := ModularOriginalRun.OriginalPair a.length

def decode {ws : List ℕ} : Option (Witness ws) → Execution (Option (Original a))
  | none => Execution.atom (pureLaw none) [] {classicalOps:=1}
  | some (x,y) =>
    let v := QRACMModularPrefix.unpack (prefix_bounds (NeZero.pos q) hp).1 x.val y.val
    Execution.atom (pureLaw (some v.1)) [] {classicalOps:=v.2,retainedRecords:=v.2}

variable (draw : ℕ → Execution (Option (ZMod q)))

def solve :=
  let prepared := prep
  let h := halves q a hp
  let body := if m₀<4 then QRACMSmallModular.run q a.get hp else
    (QRACMModularController.solve prepared.1.1 prepared.1.2 q h.2.2.2.2.2 h.2.2.2.1 draw).bind (decode q a hp)
  (body.retain (2*m₀+4)).prepend [] {classicalOps:=prepared.2,retainedRecords:=prepared.2}

theorem output (law : ∀ G∈(QRACMModularScaleLoop.make (((l₀).length+(r₀).length)+2) 1).1,
    (draw G).output=QRACMTotalAttempt.sampler l₀ r₀ q G) : (solve q a hp draw).output=QRACMModularExecution.run q a hp := by
  rw [solve,Execution.prepend_output,Execution.retain_output,QRACMModularExecution.run]
  by_cases small : m₀<4
  · simp only [ite_eq_left small]
  · simp only [ite_eq_right small,Execution.bind_output,QRACMModularController.solve_output _ _ _ _ _ _ law]
    unfold AlgorithmComposition.push
    apply DenseAlgorithmTape.law_eq_of_expect
    intro f; simp only [DenseAlgorithmLaw.bind_expect,DenseAlgorithmLaw.map_expect]
    apply congrArg _; funext o
    cases o with
    | none => change (Execution.atom (pureLaw none) [] _).output.expect f=_; rw [Execution.atom_output]; exact pure_expect ..
    | some xy =>
      obtain ⟨x,y⟩ := xy
      dsimp only [decode]
      rw [Execution.atom_output,pure_expect]
      rfl

theorem signed_list (law : ∀ G∈(QRACMModularScaleLoop.make (((l₀).length+(r₀).length)+2) 1).1,
    (draw G).output=QRACMTotalAttempt.sampler l₀ r₀ q G) :
    (2:ℝ)/3≤DenseAlgorithmLaw.success (solve q a hp draw).output ∧
    ∀xy,¬(xy.1≠xy.2 ∧ (∑i∈xy.1,(a.get i:ZMod q))=∑i∈xy.2,(a.get i:ZMod q)) →
      (solve q a hp draw).output.weight (some xy)=0 := by
  rw [output q a hp draw law]
  exact QRACMModularExecution.signed_list q a hp

end
end PESS.QRACMSignedPrefixExecution
