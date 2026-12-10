import Analysis.QRACMModularReaderLayout
import Historical.IntegerRunResourcesDecoder

/-! Inspect the early-collision entries of the same prepared rows as the
measured lookup. On a hit the remaining rows are skipped. -/
namespace PESS.QRACMModularEarly
open IntegerRunResources QRACMModularReaderLayout PESSProof.Dictionary PivotAccess
noncomputable section

def scan {p : ℕ} : List (Fin p × Row) → Option MaskPair × ℕ
  | [] => (none,1)
  | (_,row)::xs => match row.early with
    | some x => (some x,3)
    | none => let t := scan xs; (t.1,t.2+3)

theorem scan_spec {p : ℕ} (rows : List (Fin p × Row)) :
    (scan rows).1=rows.findSome? (fun row => row.2.early) ∧ (scan rows).2≤3*rows.length+1 := by
  induction rows with
  | nil => exact ⟨rfl,by simp [scan]⟩
  | cons row xs ih =>
    cases row with
    | mk i row =>
      cases E : row.early with
      | none =>
        constructor
        · simp [scan,E,ih.1]
        · change (scan ((i,row)::xs)).2≤3*(xs.length+1)+1
          simp only [scan,E]; omega
      | some x =>
        constructor
        · simp [scan,E]
        · simp only [scan,E,List.length_cons]; omega

variable {ws os : List ℕ} (c : ResidueFamily.Parameters ws os) (z : c.First)
def run :=
  letI := c.modulusNe z
  letI := c.emptyNe z
  let tab := IntegerRunResources.build ws os z.1.val 2 c.d c.w z.2
  let s := scan tab.rows.toList
  (s.1,tab.rows.size+s.2)

theorem spec : (run c z).1=PivotAccess.early (c.firstTable z) ∧ (run c z).2≤4*c.labels+1 := by
  let _ := c.modulusNe z
  let _ := c.emptyNe z
  let tab := IntegerRunResources.build ws os z.1.val 2 c.d c.w z.2
  have H := scan_spec tab.rows.toList
  have sz : tab.rows.size=c.labels := by simp [tab,IntegerRunResources.build]
  refine ⟨H.1.trans (IntegerRunResources.early_eq ws os z.1.val 2 c.d c.w z.2),?_⟩
  change tab.rows.size+(scan tab.rows.toList).2≤_
  have n := H.2
  rw [Array.length_toList,sz] at n
  omega

end
end PESS.QRACMModularEarly
