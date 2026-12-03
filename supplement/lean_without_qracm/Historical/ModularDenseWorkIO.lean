import Historical.IntegerFairOriginal
import Historical.IntegerRunResourcesTerminal
import Historical.IntegerCandidateRecovery

/-! Ordinary binary padding and witnessed unpadding. Costs include traversing
the actual two selected-index lists, restoring masks in order and rechecking
their modular sums. -/
namespace PESS.ModularDenseWorkIO
open PivotAccess PaddedDense IntegerRunResources IntegerHeadlinePrimary

def binary (q : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([],1)
  | s+1 =>
    let t := binary (2*q) s
    (q::t.1,t.2+3)

private theorem binary_spec (q s : ℕ) :
    (binary q s).1=binaryWeights q s ∧ (binary q s).2=3*s+1 := by
  induction s generalizing q with
  | zero => simp [binary,binaryWeights]
  | succ s ih =>
    obtain ⟨val,work⟩ := ih (2*q)
    simp only [binary,binaryWeights,val,work,true_and]
    omega

/-- Append doubled-modulus weights after counting and copying the prefix.
The size computation takes at most one bit step per appended weight. -/
def pad (ws : List ℕ) (q : ℕ) : List ℕ × ℕ :=
  let m := ws.length
  let b := binary q m.size
  (ws++b.1,2*m+m.size+b.2+2)

theorem pad_spec (ws : List ℕ) (q : ℕ) :
    (pad ws q).1=padded ws q ∧ (pad ws q).2≤4*(padded ws q).length+3 := by
  obtain ⟨val,work⟩ := binary_spec q ws.length.size
  simp only [pad,padded,val,work,List.length_append,binaryWeights_length,true_and]
  omega

noncomputable section
open Classical
open scoped BigOperators
open IntegerCandidateWork

/-- Restore a mask by looking up each index in the selected-index list.
Its length is computed once before the per-index searches. -/
def mask {m : ℕ} (s : Finset (Fin m)) : Mask × ℕ :=
  let ls := s.toList
  let C := ls.length
  let r := fun i => rankIn i ls
  (List.ofFn (fun i => decide ((r i).1<C)),(∑ i, ((r i).2+2))+2*C+2)

theorem mask_value {m : ℕ} (s : Finset (Fin m)) :
    (mask s).1=List.ofFn (fun i => decide (i∈s)) := by
  unfold mask
  apply congrArg List.ofFn
  funext i
  simp only [(rankIn_spec ..).1,List.idxOf_lt_length_iff,Finset.mem_toList]

theorem mask_work {m : ℕ} (s : Finset (Fin m)) :
    (mask s).2 ≤ m*(m+3)+2*m+2 := by
  have c : s.toList.length≤m := by simpa using Finset.card_le_univ s
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Nat.add_le_add_right ((rankIn_spec i s.toList).2.trans (Nat.add_le_add_right c 1)) 2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change (∑ i, ((rankIn i s.toList).2+2))+2*s.toList.length+2 ≤ _
  change _ ≤ m*(m+3) at h
  exact Nat.add_le_add_right (Nat.add_le_add h (Nat.mul_le_mul_left 2 c)) 2

/-- Two length scans, distinctness, the two subset sums and two residues.
The positive branch transports the already-checked lengths into the result type. -/
def validate (ws : List ℕ) (q : ℕ) (x y : Mask) : Option (ModularBranchLaw.Witness ws) × ℕ :=
  let a := lengthIs ws.length x
  let b := lengthIs ws.length y
  let e := equalBits x y
  let sk := sumKey ws x
  let tk := sumKey ws y
  let cost := ws.length+a.2+b.2+e.2+sk.2+tk.2+9
  let out := if h : a.1=true ∧ b.1=true ∧ e.1=false ∧ sk.1%q=tk.1%q then
    some (⟨x,(lengthIs_value ws.length x).mp h.1⟩,⟨y,(lengthIs_value ws.length y).mp h.2.1⟩)
    else none
  (out,cost)

theorem validate_value (ws : List ℕ) (q : ℕ) (x y : Mask) :
    (validate ws q x y).1=ModularBranchLaw.check ws q (some (x,y)) := by
  unfold validate ModularBranchLaw.check originalSolution
  simp only [lengthIs_value,equalBits_value,decide_eq_false_iff_not,sumKey_value]

theorem validate_work (ws : List ℕ) (q : ℕ) (x y : Mask) (hl : x.length≤ws.length) :
    (validate ws q x y).2≤6*ws.length+14 := by
  have a := lengthIs_work ws.length x
  have b := lengthIs_work ws.length y
  have e := equalBits_work x y
  have s := sumKey_work ws x
  have t := sumKey_work ws y
  dsimp only [validate]; omega

/-- Decoder for the concrete outcome, including the possibility of failure. -/
def decode (ws : List ℕ) (q : ℕ) :
    Option (IntegerDenseRun.Pair (padded ws q).length) →
      Option (ModularBranchLaw.Witness ws) × ℕ
  | none => (none,1)
  | some z =>
    let x := mask z.1
    let y := mask z.2
    let vx := x.1.take ws.length
    let vy := y.1.take ws.length
    let w := validate ws q vx vy
    (w.1,x.2+y.2+4*ws.length+w.2+4)

theorem decode_value (ws : List ℕ) (q : ℕ) (o : Option (IntegerDenseRun.Pair (padded ws q).length)) :
    (decode ws q o).1 = ModularBranchLaw.check ws q
      (o.map (fun u => originalPair ws.length
        (List.ofFn (fun i => decide (i∈u.1)), List.ofFn (fun i => decide (i∈u.2))))) := by
  cases o with
  | none => rfl
  | some u => simp only [decode,Option.map_some,validate_value,mask_value,originalPair]

theorem reservation (ws : List ℕ) (q : ℕ) (o : Option (IntegerDenseRun.Pair (padded ws q).length)) :
    (pad ws q).2+(decode ws q o).2 ≤ 40*((padded ws q).length+1)^2 := by
  have h := (pad_spec ws q).2
  let m := (padded ws q).length
  have hm : ws.length≤m := by rw [show m=ws.length+ws.length.size from padded_length ws q]; omega
  change (pad ws q).2 ≤ 4*m+3 at h
  cases o with
  | none =>
    change (pad ws q).2+1≤40*(m+1)^2
    nlinarith
  | some u =>
    have x := mask_work u.1
    have y := mask_work u.2
    change (mask u.1).2≤m*(m+3)+2*m+2 at x
    change (mask u.2).2≤m*(m+3)+2*m+2 at y
    have v := validate_work ws q ((mask u.1).1.take ws.length) ((mask u.2).1.take ws.length)
      (List.length_take_le ..)
    simp only [decode]
    change _≤40*(m+1)^2
    nlinarith

end
end PESS.ModularDenseWorkIO
