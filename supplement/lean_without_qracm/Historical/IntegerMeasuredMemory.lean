import Historical.IntegerSortMemory
import Historical.IntegerMeasuredBudget

/-! Measured-address scans can materialize both all address tuples and all
successful masks at once. The bound applies before any collision has been
found, including unsuccessful label/rank searches. -/
namespace PESS.IntegerPhaseMemory
open PivotAccess IntegerMeasuredScan IntegerMeasuredBudget IntegerHeadlineBudget
open PESS.CorrectionAccess
open scoped BigOperators

/-- Handles for the list spine, the pair, and each of its masks, plus one
word per Boolean mask entry (without packing). -/
def pairPayload (xs : List MaskPair) := (xs.map fun z => z.1.length+z.2.length+4).sum

theorem gathered_payload (ws os : List ℕ) (p d w : ℕ) [NeZero (modulus ws p)]
    [NeZero (modulus [] p)] {t : ℕ} (tape : Fin t → Fin p) (cap : ℕ) (ts : List ℤ) :
    pairPayload (gathered ws os p d w tape cap ts).1 ≤
      (ws.length+os.length+4)*(visits ts t cap).length := by
  rw [gathered_value,visits_length]
  let F := PivotAccess.build ws os p d w tape
  let xs := candidates F ws os t cap ts
  have sizes (x : MaskPair) (hx : x∈xs) :
      x.1.length+ x.2.length+4 = ws.length+os.length+4 := by
    obtain ⟨s,_,i,_,j,_,he⟩ := (candidate_iff F ws os t cap ts x).mp hx
    obtain ⟨h₁,h₂,_⟩ := read_sound F ws os cap s i j he
    rw [h₁,h₂]
  have all (ys : List MaskPair) (ok : ∀ y∈ys,y∈xs) :
      pairPayload ys=(ws.length+os.length+4)*ys.length := by
    induction ys with
    | nil => simp [pairPayload]
    | cons x ys ih =>
      have hh := sizes x (ok x (by simp))
      have tl := ih (fun y hy => ok y (by simp [hy]))
      simp only [pairPayload,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
      omega
  change pairPayload xs ≤ _
  rw [all xs (fun _ h=>h)]
  exact Nat.mul_le_mul_left _ (candidate_count F ws os t cap ts)

/-- Every materialized visit stores a target, label, rank, and spine
reference. All retained mask pairs coexist with the addresses. -/
def measuredCells (ws os : List ℕ) (p w q r : ℕ) [NeZero (modulus ws p)]
    [NeZero (modulus [] p)] (tape : Fin (4000*w) → Fin p) :=
  let d := radius ws.length
  let cap := correctionCap d os.length w
  let ts := lifts q r ((ws.sum+os.sum)/q)
  4*(visits ts (4000*w) cap).length+
    pairPayload (gathered ws os p d w tape cap ts).1

theorem measured_cells_le (ws os : List ℕ) (p w q r : ℕ) [NeZero (modulus ws p)]
    [NeZero (modulus [] p)] (tape : Fin (4000*w) → Fin p) :
    measuredCells ws os p w q r tape ≤ (ws.length+os.length+8)*scanOps ws os p w q r tape := by
  let d := radius ws.length
  let cap := correctionCap d os.length w
  let ts := lifts q r ((ws.sum+os.sum)/q)
  let visitsN := (visits ts (4000*w) cap).length
  have charges : visitsN ≤ scanOps ws os p w q r tape := by
    dsimp only [scanOps]
    change visitsN ≤ _+ (4*visitsN+4000*w+ws.length+os.length+10)
    omega
  have h := gathered_payload ws os p d w tape cap ts
  change _ ≤ (ws.length+os.length+4)*visitsN at h
  change 4*visitsN+_ ≤ _
  apply le_trans _ (Nat.mul_le_mul_left (ws.length+os.length+8) charges)
  nlinarith only [h]

theorem visit_fields (ts : List ℤ) (t cap : ℕ) (a : Address t) (h : a∈visits ts t cap) :
    a.1∈ts ∧ a.2.1.val.size ≤ t.size ∧ a.2.2.size ≤ cap.size := by
  obtain ⟨v,hv,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨j,hmem,rfl⟩ := List.mem_map.mp hj
  exact ⟨hv,Nat.size_le_size i.isLt.le,Nat.size_le_size (List.mem_range.mp hmem).le⟩

theorem lifted_address_width (ws os : List ℕ) (q r t cap : ℕ) (a : Address t)
    (h : a∈visits (lifts q r ((ws.sum+os.sum)/q)) t cap) :
    a.1.natAbs.size ≤ (r+ws.sum+os.sum).size ∧
    a.2.1.val.size ≤ t.size ∧ a.2.2.size ≤ cap.size := by
  obtain ⟨ht,hi,hj⟩ := visit_fields _ _ _ _ h
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp ht
  have bound : j≤(ws.sum+os.sum)/q := by have := List.mem_range.mp mem; omega
  have p : q*j ≤ ws.sum+os.sum := (Nat.mul_le_mul_left q bound).trans (by
    simpa only [Nat.mul_comm q] using Nat.div_mul_le_self (ws.sum+os.sum) q)
  refine ⟨?_,hi,hj⟩
  rw [←eq]
  apply Nat.size_le_size
  change r+q*j ≤ _
  omega

end PESS.IntegerPhaseMemory
