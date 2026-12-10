import Analysis.IntegerSmallPlan
import Analysis.QRACMExecutionBudget

/-! Classical input conversion for the near-branch decoder. The two measured
sets initialize two Boolean arrays on prefix coordinates. The existing
counted kernel then emits original index lists. Their interpretation as
finite sets specifies the returned witness. -/
namespace PESS.QRACMNearMaskLift
open HybridExecution IntegerSmallLiftWork DenseBin DenseAlgorithmLaw
noncomputable section
open Classical

def flags {m : ℕ} : List (Fin m) → Vector Bool m × ℕ
  | [] => (Vector.replicate m false,m+1)
  | i::xs => let t := flags xs; (t.1.set i.val true,t.2+m+3)

theorem flags_spec {m : ℕ} (xs : List (Fin m)) :
    (∀j : Fin m,(flags xs).1[j.val]=true ↔ j∈xs) ∧ (flags xs).2=(m+3)*xs.length+m+1 := by
  induction xs with
  | nil => simp [flags]
  | cons i xs ih =>
    constructor
    · intro j
      by_cases h : i=j
      · subst j; simp [flags]
      · have ind : i.val≠j.val := fun e=>h (Fin.ext e)
        simp [flags,ind,Ne.symm h,ih.1 j]
    · change (flags xs).2+m+3=(m+3)*(xs.length+1)+m+1
      rw [ih.2]; ring

def bitmap {m : ℕ} (s : Finset (Fin m)) := flags s.toList

theorem bitmap_spec {m : ℕ} (s : Finset (Fin m)) :
    selected (fun i : Fin m=>(bitmap s).1[i.val])=s ∧ (bitmap s).2≤(m+3)*m+m+1 := by
  have H := flags_spec s.toList
  constructor
  · ext i
    have V := (H.1 i).trans Finset.mem_toList
    constructor
    · intro hi; exact V.mp (Finset.mem_filter.mp hi).2
    · intro hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,V.mpr hi⟩
  · unfold bitmap; rw [H.2,Finset.length_toList]
    gcongr; exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)

variable {m n : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ} (K : IntegerSmallPlan.Kernel b a)

def code (x : Finset (Fin m) × Finset (Fin m)) :=
  let u := bitmap x.1
  let v := bitmap x.2
  let p := K.maskCode.run (Equiv.refl _) (fun i=>u.1[i.val]) (fun i=>v.1[i.val])
  (p.1,u.2+v.2+p.2+2)

def fee (n : ℕ) := 2*((n+3)*n+n+1)+20*n+14

theorem code_spec (x : Finset (Fin m) × Finset (Fin m)) (le : m≤n) :
    ((code K x).1.1.toFinset,(code K x).1.2.toFinset)=K.liftPair x.1 x.2 ∧ (code K x).2≤fee n := by
  let u := fun i : Fin m=>(bitmap x.1).1[i.val]
  let v := fun i : Fin m=>(bitmap x.2).1[i.val]
  have E := K.maskCode.agrees (Equiv.refl _) u v
  have T := K.maskCode.work (Equiv.refl _) u v
  have L := bitmap_spec x.1
  have R := bitmap_spec x.2
  have h : (m+3)*m+m+1≤(n+3)*n+n+1 := by gcongr
  constructor
  · have L' : selected u=x.1 := L.1
    have R' : selected v=x.2 := R.1
    simp only [L',R',Equiv.refl_toEmbedding,Finset.map_refl] at E
    apply Prod.ext
    · ext i; have P := Finset.ext_iff.mp E.1 i
      simpa only [code,List.mem_toFinset,u,v] using P
    · ext i; have P := Finset.ext_iff.mp E.2 i
      simpa only [code,List.mem_toFinset,u,v] using P
  · change (bitmap x.1).2+(bitmap x.2).2+(K.maskCode.run (Equiv.refl _) u v).2+2≤_
    unfold fee; omega

def emit : Option (Finset (Fin m) × Finset (Fin m)) → Execution (Option (Finset (Fin n) × Finset (Fin n)))
  | none => Execution.atom (pureLaw none) [] {classicalOps:=1}
  | some x => let p := code K x
              Execution.atom (pureLaw (some (p.1.1.toFinset,p.1.2.toFinset))) [] {classicalOps:=p.2,retainedRecords:=p.2}

theorem emit_output (x : Option (Finset (Fin m) × Finset (Fin m))) (le : m≤n) :
    (emit K x).output=pureLaw (x.map (fun p=>K.liftPair p.1 p.2)) := by
  cases x with
  | none => exact Execution.atom_output ..
  | some p => simp only [emit,Execution.atom_output,Option.map_some,(code_spec K p le).1]

theorem emit_fits (x : Option (Finset (Fin m) × Finset (Fin m))) (le : m≤n) (bits : ℕ) :
    QRACMExecutionBudget.Fits (emit K x) (fee n:ℝ) bits := by
  apply QRACMExecutionBudget.of_path; intro i
  cases x with
  | none =>
    have w : 1≤fee n := by unfold fee; omega
    exact ⟨by exact_mod_cast w,Nat.zero_le _,by exact_mod_cast Nat.zero_le (fee n)⟩
  | some p =>
    have h := (code_spec K p le).2
    exact ⟨by exact_mod_cast h,Nat.zero_le _,by exact_mod_cast h⟩

end
end PESS.QRACMNearMaskLift
