import Analysis.QRACMModularWitnesses
import Analysis.QRACMHalfTestExecution

/-! Classical validation of the measured pair. One word loop reads both masks
and the original weights, accumulates the two sums, and compares mask bits. -/
namespace PESS.QRACMModularValidation
open ClassicalCoordinates ModularBranchLaw QRACMRecovery
noncomputable section
open Classical

def scan : List ℕ → List Bool → List Bool → Run (ℕ×ℕ×Bool)
  | w::ws,a::xs,b::ys =>
    let t := scan ws xs ys
    ⟨((if a then w else 0)+t.value.1,(if b then w else 0)+t.value.2.1,decide (a≠b) || t.value.2.2),
      .read::.read::.read::.compare::.compare::.compare::.add::.add::.write::.write::.write::t.trace⟩
  | _,_,_ => ⟨(0,0,false),[.write,.write,.write]⟩

theorem scan_spec (ws : List ℕ) (xs ys : List Bool) (xlen : xs.length=ws.length) (ylen : ys.length=ws.length) :
    (scan ws xs ys).value=(PESSProof.Integer.selectedSum ws xs,PESSProof.Integer.selectedSum ws ys,decide (xs≠ys)) ∧
    (scan ws xs ys).cost=11*ws.length+3 := by
  induction ws generalizing xs ys with
  | nil => simp_all [scan,Run.cost,PESSProof.Integer.selectedSum]
  | cons w ws ih =>
    cases xs with
    | nil => simp at xlen
    | cons a xs =>
      cases ys with
      | nil => simp at ylen
      | cons b ys =>
        have H := ih xs ys (by simpa using xlen) (by simpa using ylen)
        refine ⟨?_,?_⟩
        · simp only [scan,H.1,PESSProof.Integer.selectedSum]
          by_cases k : a=b <;> by_cases l : xs=ys <;> simp [k,l]
        · change (scan ws xs ys).cost+11=11*(ws.length+1)+3
          rw [H.2]; omega

variable (ws os : List ℕ) (q : ℕ)
local notation "ell" => ws.length+os.length
def merge (p : Input ws os) : Word (ws++os) :=
  ⟨p.1.val++p.2.val,by simp [p.1.property,p.2.property]⟩

def check : Option (Witnesses ws os) → Run (Option (Witness (ws++os)))
  | none => ⟨none,[.compare]⟩
  | some (a,b) =>
    let x := QRACMHalfTestExecution.copyWord (merge ws os a)
    let y := QRACMHalfTestExecution.copyWord (merge ws os b)
    let t := scan (ws++os) x.value.val y.value.val
    ⟨if t.value.2.2 && decide (t.value.1%q=t.value.2.1%q) then some (x.value,y.value) else none,
      x.trace++y.trace++t.trace++[.remainder,.remainder,.compare,.compare,.write]⟩

theorem spec (o : Option (Witnesses ws os)) :
    (check ws os q o).value=ModularBranchLaw.check (ws++os) q
      (o.map (mergePair ∘ witnessMasks ws os)) ∧ (check ws os q o).cost≤15*(ell)+8 := by
  cases o with
  | none => exact ⟨rfl,by change 1≤_; omega⟩
  | some ab =>
    obtain ⟨a,b⟩ := ab
    let x := merge ws os a
    let y := merge ws os b
    have X : (QRACMHalfTestExecution.copyWord x).value=x := Subtype.ext (QRACMHalfTestExecution.copyMask_spec _).1
    have Y : (QRACMHalfTestExecution.copyWord y).value=y := Subtype.ext (QRACMHalfTestExecution.copyMask_spec _).1
    have H := scan_spec (ws++os) x.val y.val x.property y.property
    constructor
    · change (if _ then some ((QRACMHalfTestExecution.copyWord x).value,(QRACMHalfTestExecution.copyWord y).value) else none)=_
      rw [X,Y]
      simp only [H.1,Bool.and_eq_true,decide_eq_true_eq]
      change (if x.val≠y.val ∧ PESSProof.Integer.selectedSum (ws++os) x.val%q=PESSProof.Integer.selectedSum (ws++os) y.val%q then some (x,y) else none) = ModularBranchLaw.check (ws++os) q (some (x.val,y.val))
      unfold ModularBranchLaw.check PaddedDense.originalSolution
      simp only [x.property,y.property,true_and]
      split <;> simp_all
    · have C (z : Word (ws++os)) : (QRACMHalfTestExecution.copyWord z).trace.length=2*(ell) := by
        simpa [QRACMHalfTestExecution.copyWord,Run.cost,z.property] using (QRACMHalfTestExecution.copyMask_spec z.val).2
      change ((QRACMHalfTestExecution.copyWord x).trace++(QRACMHalfTestExecution.copyWord y).trace++
        (scan (ws++os) (QRACMHalfTestExecution.copyWord x).value.val (QRACMHalfTestExecution.copyWord y).value.val).trace++
        [Operation.remainder,.remainder,.compare,.compare,.write]).length≤_
      have length : (scan (ws++os) x.val y.val).trace.length=11*(ell)+3 := by simpa [Run.cost] using H.2
      simp only [List.length_append,X,Y,C,length,List.length_cons,List.length_nil]
      omega

end
end PESS.QRACMModularValidation
