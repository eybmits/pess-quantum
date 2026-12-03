import Historical.WindowCappedRelation
import Historical.WindowCappedPivot

/-! The noninjective-half test on the same reduced weights and original half
word keys as compressed-table recovery. Both returned mask lists are built
from measured ternary digits. A failed scan is allowed. -/
namespace PESS.WindowCappedHalfTest
open HybridExecution ClassicalCoordinates DenseBin DenseAlgorithmLaw AlgorithmComposition
open ModularBranchLaw WindowCappedSigns WindowCappedPivot WindowCappedRelation
open scoped BigOperators

noncomputable section
variable (ws : List ℕ) (q : ℕ) [NeZero q]

/-- The original coefficient words are materialized once with classical addresses. -/
def coefficients (i : Fin ws.length) : ZMod q :=
  let a := ws.toArray.map (fun w : ℕ => (w:ZMod q))
  a[i.val]'(by simp [a])

omit [NeZero q] in
private theorem coefficient_eq (i : Fin ws.length) : coefficients ws q i = (ws.get i : ZMod q) := by
  simp [coefficients]

def out (w : Masks ws.length) : Witness ws :=
  (⟨List.ofFn (fun i => (w i).1),List.length_ofFn⟩,⟨List.ofFn (fun i => (w i).2),List.length_ofFn⟩)

private def indexSet (x : Word ws) := Finset.univ.filter (fun j : Fin ws.length => x.val[j.val]!)

private theorem selected {m : ℕ} (weights : Fin m → ℕ) (f : Fin m → Bool) :
    PESSProof.Integer.selectedSum (List.ofFn weights) (List.ofFn f)=∑ i, if f i then weights i else 0 := by
  induction m with
  | zero => simp [PESSProof.Integer.selectedSum]
  | succ m ih => rw [List.ofFn_succ,List.ofFn_succ,PESSProof.Integer.selectedSum,ih,Fin.sum_univ_succ]

private theorem rebuild (x : Word ws) : List.ofFn (fun j : Fin ws.length => x.val[j.val]!)=x.val := by
  obtain ⟨xs,h⟩ := x
  dsimp only
  generalize n_eq : ws.length=n at h ⊢
  subst n
  rw [←h]
  exact (congrArg List.ofFn (funext (fun j : Fin xs.length => getElem!_pos xs j.val j.isLt))).trans
    (List.ofFn_get xs)

private theorem index_injective : Function.Injective (indexSet ws) := by
  intro x y h
  have eq (i : Fin ws.length) : x.val[i.val]! = y.val[i.val]! := by
    have H : i ∈ indexSet ws x ↔ i∈indexSet ws y := h ▸ Iff.rfl
    simp only [indexSet,Finset.mem_filter,Finset.mem_univ,true_and] at H
    cases a : x.val[i.val]! <;> cases b : y.val[i.val]! <;> simp_all
  apply Subtype.ext
  calc x.val = _ := (rebuild ws x).symm
       _ = _ := congrArg List.ofFn (funext eq)
       _ = y.val := rebuild ws y

private theorem key_indices (x : Word ws) : key ws q x=total (coefficients ws q) (indexSet ws x) := by
  have h := selected ws.get (fun j : Fin ws.length => x.val[j.val]!)
  rw [List.ofFn_get,rebuild ws x] at h
  unfold key
  rw [h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [indexSet,coefficient_eq]

theorem valid_pair (w : Masks ws.length) (H : valid (coefficients ws q) w) :
    (out ws w).1 ≠ (out ws w).2 ∧ key ws q (out ws w).1=key ws q (out ws w).2 := by
  have l : indexSet ws (out ws w).1=Finset.univ.filter (fun j => (w j).1) := by ext; simp [indexSet,out]
  have r : indexSet ws (out ws w).2=Finset.univ.filter (fun j => (w j).2) := by ext; simp [indexSet,out]
  refine ⟨fun eq => H.1 (l.symm.trans ((congrArg (indexSet ws) eq).trans r)),?_⟩
  rw [key_indices,key_indices,l,r]
  exact H.2

def emit (o : Option (Masks ws.length)) : Run (Option (Witness ws)) :=
  ⟨o.map (out ws),List.replicate (2*ws.length+2) .write⟩

/-- Read coefficients once and materialize both returned boolean lists. -/
def test : Execution (Option (Witness ws)) :=
  let e := WindowCappedRelation.run (coefficients ws q)
  (e.processed (emit ws) (3*ws.length+4)).prepend [] {classicalOps := 5*ws.length+3,retainedRecords := 3*ws.length+4}

private theorem output : (test ws q).output =
    push (WindowCappedRelation.run (coefficients ws q)).output (out ws) := by
  rw [test,Execution.prepend_output,Execution.processed_output]
  rfl

theorem sound (u : Witness ws) (bad : ¬(u.1≠u.2 ∧ key ws q u.1=key ws q u.2)) :
    (test ws q).output.weight (some u)=0 := by
  rw [output]
  exact push_support _ _ (valid (coefficients ws q))
    (fun u : Witness ws => u.1≠u.2 ∧ key ws q u.1=key ws q u.2)
    (WindowCappedRelation.valid_output _) (valid_pair ws q) u bad

theorem noninjective (bad : ¬Function.Injective (key ws q)) :
    (1:ℝ)/4 ≤ DenseAlgorithmLaw.success (test ws q).output := by
  rw [output,AlgorithmComposition.push_success]
  apply WindowCappedRelation.find
  by_contra! no
  apply bad
  intro x y e
  apply index_injective ws
  by_contra ne
  exact no _ _ ne (((key_indices ws q x).symm.trans e).trans (key_indices ws q y))

def time := 5*ws.length+3+
  (3*ws.length+2+ws.length*(armFactor ws.length q.size*WindowCappedThirds.scale ws.length)+(2*ws.length+2))

theorem time_bound : (test ws q).WorkBound (time ws q:ℝ) := by
  let e := WindowCappedRelation.run (coefficients ws q)
  let h := WindowCappedRelation.runtime (coefficients ws q)
  have F (o : Option (Masks ws.length)) : (emit ws o).cost ≤ 2*ws.length+2 := by simp [emit,Run.cost]
  let records := 3*ws.length+4
  have done := Execution.processed_workBound e (emit ws) records _ _ h F
  let ops : Usage := {classicalOps := 5*ws.length+3,retainedRecords := records}
  have H := Execution.prepend_workBound (e.processed (emit ws) records) [] ops _ done
  simpa only [test,time,e,records,ops,Usage.work,Nat.add_zero,Nat.cast_add] using H

theorem memory_bound : (test ws q).SpaceBound
    (WindowCappedTestBudget.bitFactor ws.length q.size)
    (max (memoryFactor ws.length*WindowCappedThirds.scale ws.length) (3*ws.length+4)) := by
  let e := WindowCappedRelation.run (coefficients ws q)
  have H := Execution.processed_space e (emit ws) _ _ (3*ws.length+4) (WindowCappedRelation.memory _)
  exact Execution.prepend_space _ _ _ _ _ H ⟨Nat.zero_le _,le_max_right ..⟩

end
end PESS.WindowCappedHalfTest
