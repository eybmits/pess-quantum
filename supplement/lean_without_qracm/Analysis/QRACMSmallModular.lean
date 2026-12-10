import Historical.WindowOriginal
import PESS.HybridClassicalExecution
import Historical.ModularOriginalRun

/-! A bounded-prefix fallback operates on the original input and copies the
two measured masks to original indices. The counter visits each digit once. -/
namespace PESS.QRACMSmallModular
open scoped BigOperators
open DenseBin DenseAlgorithmLaw HybridExecution ClassicalCoordinates PaperModular PaperTradeoff
noncomputable section
open Classical

variable {m n : ℕ} (hm : m≤n)

def scan (x : Mask m) : List (Fin m) → Run (List (Fin n))
  | [] => ⟨[],[.compare]⟩
  | i::is =>
    let t := scan x is
    if x.val i=1 then ⟨embedIndex hm i::t.value,.read::.compare::.write::t.trace⟩
    else ⟨t.value,.read::.compare::t.trace⟩

theorem scan_spec (x : Mask m) (l : List (Fin m)) :
    (scan hm x l).value=(l.filter (fun i=>decide (x.val i=1))).map (embedIndex hm) ∧
    (scan hm x l).cost≤3*l.length+1 := by
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl 1⟩
  | cons i l ih =>
    constructor
    · by_cases h : x.val i=1 <;> simp [scan,h,ih.1]
    · have h := ih.2
      by_cases yes : x.val i=1 <;> simp only [scan,yes,↓reduceIte,List.length_cons] <;>
        unfold Run.cost at h ⊢ <;> simp only [List.length_cons] <;> omega

def copy (x : Mask m) : Run (Finset (Fin n)) :=
  let ids := List.finRange m
  let t := scan hm x ids
  let unique : t.value.Nodup := by
    rw [show t.value=(ids.filter fun i=>decide (x.val i=1)).map (embedIndex hm) from (scan_spec hm x ids).1]
    exact ((List.nodup_finRange m).filter _).map (embedIndex hm).injective
  ⟨⟨t.value,unique⟩,(ids.map (fun _=>Operation.write))++t.trace⟩

theorem copy_spec (x : Mask m) : (copy hm x).value=indices hm x ∧ (copy hm x).cost≤4*m+1 := by
  have H := scan_spec hm x (List.finRange m)
  constructor
  · ext v
    change v∈(scan hm x (List.finRange m)).value ↔ _
    rw [H.1]
    simp [indices,subset]
  · have h := H.2
    simp only [List.length_finRange] at h
    change ((List.finRange m).map (fun _=>Operation.write) ++ (scan hm x (List.finRange m)).trace).length≤_
    simp only [List.length_append,List.length_map,List.length_finRange]
    change m+(scan hm x (List.finRange m)).cost≤_
    omega

def outputRun : Option (Mask m × Mask m) → Run (Option (Finset (Fin n) × Finset (Fin n)))
  | none => ⟨none,[.compare]⟩
  | some (x,y) =>
    let l := copy hm x
    let r := copy hm y
    ⟨some (l.value,r.value), .compare::(l.trace++r.trace)⟩

theorem output_spec (v : Option (Mask m × Mask m)) :
    (outputRun hm v).value=v.map (fun xy=>(indices hm xy.1,indices hm xy.2)) ∧
    (outputRun hm v).cost≤8*m+3 := by
  cases v with
  | none => exact ⟨rfl,by change 1≤_; omega⟩
  | some xy =>
    obtain ⟨x,y⟩ := xy
    exact ⟨by simp [outputRun,(copy_spec hm x).1,(copy_spec hm y).1], by
      change ((copy hm x).trace++(copy hm y).trace).length+1≤_
      rw [List.length_append]
      have h := (copy_spec hm x).2; have k := (copy_spec hm y).2
      unfold Run.cost at h k; omega⟩

variable (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
omit [NeZero q] in
private theorem cap : 1<2^(prefixLength q) := by
  unfold prefixLength
  exact Nat.one_lt_pow (by omega) (by decide)

def run := (PaperWindowOriginal.prepared n q a 1 (by decide) (cap q)).processed
    (outputRun (prefix_bounds (NeZero.pos q) hp).1) (8*prefixLength q+3)

theorem correct :
    (2:ℝ)/3≤success (run q a hp).output ∧
    ∀ xy, ¬(xy.1≠xy.2 ∧ (∑i∈xy.1,(a i:ZMod q))=∑i∈xy.2,(a i:ZMod q)) →
       (run q a hp).output.weight (some xy)=0 := by
  let h := (prefix_bounds (NeZero.pos q) hp).1
  let f (xy : Mask (prefixLength q) × Mask (prefixLength q)) := (indices h xy.1,indices h xy.2)
  let e := PaperWindowOriginal.prepared n q a 1 (by decide) (cap q)
  have out : (run q a hp).output=AlgorithmComposition.push e.output f := by
    rw [run,Execution.processed_output]
    unfold AlgorithmComposition.push
    congr 1; funext v; exact (output_spec h v).1
  have H := PaperWindowOriginal.all_budgets n q a hp 1 (by decide) (cap q)
  rw [out,AlgorithmComposition.push_success]
  exact ⟨H.2.1,AlgorithmComposition.push_support _ _ _ _ H.1 (fun _ hx => hx)⟩

theorem resources :
    let m:=prefixLength q
    (run q a hp).WorkBound ((PaperWindowModular.polynomial m:ℝ)*(1+Real.sqrt (2^m:ℕ))+(8*m+3:ℕ)) ∧
    (run q a hp).SpaceBound (PaperWindowModular.bits m) (max (m+PaperWindowModular.records m 1) (8*m+3)) := by
  intro m
  have H := PaperWindowOriginal.all_budgets n q a hp 1 (by decide) (cap q)
  refine ⟨Execution.processed_workBound _ _ _ _ _ ?_ (fun v=>(output_spec _ v).2),
    Execution.processed_space _ _ _ _ _ H.2.2.2⟩
  simpa only [Nat.cast_one,div_one] using H.2.2.1

end
end PESS.QRACMSmallModular
