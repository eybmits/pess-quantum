import Historical.IntegerOrdinaryOverhead
import Historical.IntegerSortMemory

/-! Classical input/control buffers and both complete balanced-test tries on
each cut of every examined prefix. Base masks are stored once. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerHeadlineBudget IntegerHeadlineThreshold IntegerFiniteWork
open IntegerShortWork PESSProof.Dictionary IntegerStructure IntegerInputWork IntegerCandidateWork
open IntegerHeadlineStructure IntegerHeadlineCore CoreFamilyUniform
open scoped BigOperators
set_option maxHeartbeats 800000

def preprocessingCells {R : Type*} [CommSemiring R] (n : R) :=
  5*(n+1)*n+4*n + (n+1)*(20*(n+1)^2+30)+2^45

theorem prepare_sorted_cells {n : ℕ} (a : Fin n → ℕ) :
    3*(IntegerInputWork.prepare a).entries.size+
      sortNodes (fun (x y : ℕ ×ₗ Fin n) => decide (x≤y)) (List.ofFn (fun i => (a i,i)))
      ≤ preprocessingCells n := by
  let cmp (x y : ℕ ×ₗ Fin n) := decide (x≤y)
  let arr : List (ℕ ×ₗ Fin n) := List.ofFn (fun i => (a i,i))
  have sc := (sort_nodes_le cmp arr).trans (SortCost.sort_work_bound cmp arr)
  have len : arr.length=n := List.length_ofFn
  rw [len] at sc
  rw [IntegerInputWork.prepare_entries,Array.size_ofFn]
  have l := Nat.log2_le_self n
  have mul := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 5 (Nat.add_le_add_right l 1))
  change 3*n+sortNodes cmp arr ≤ _
  dsimp [preprocessingCells]
  nlinarith only [sc,mul]

theorem candidate_buffers {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) :
    let l := IntegerCandidateWork.prepare b p t
    let m := (descriptor b p t).dimension
    l.live.size+l.natural.length+6*m+2*n+4 ≤ 20*(n+1)^2+30 := by
  dsimp only
  have h := ClassicalDescriptionTransport.family_dimension (two n) b (fun _=>Nat.le_succ 1) p t
  have idx := ClassicalCoreData.fields_value (two n) b (fun _=>Nat.le_succ 1) p t
  have nn := List.length_filter_le (fun i => decide ((descriptor b p t).radix i=2))
    (List.finRange (descriptor b p t).dimension)
  simp only [List.length_finRange] at nn
  simp only [IntegerCandidateWork.prepare,ClassicalCoreData.fields_value,List.size_toArray,List.length_map,indices]
  dsimp only [descriptor] at nn ⊢
  nlinarith

theorem base_mask_cells (n : ℕ) (hn : n<32) :
    ((domain n).1.map fun x=>x.length+2).sum+4*(n+1)^2+2^n ≤ 2^45 := by
  rw [domain_value]
  let g := PESSProof.Integer.masks n
  have all (xs : List (List Bool)) (good : ∀ x∈xs,x∈g) :
      (xs.map fun x=>x.length+2).sum=(n+2)*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := (PESSProof.Integer.mem_masks_iff n x).mp (good x (by simp))
      have s := ih (fun y hy=>good y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
      omega
  rw [all g (fun _ h=>h),PESSProof.Integer.masks_length]
  have hp : 2^n≤2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.mul_le_mul (show n+2≤33 by omega) hp
  have u := Nat.pow_le_pow_left (show n+1≤32 by omega) 2
  omega

private theorem split_sum : ∀ (ws : List ℕ) (t : ℕ),
    (cut t ws).1.sum + (cut t ws).2.sum = ws.sum
  | [], _ => rfl
  | [_], _ => by simp [cut]
  | a::b::ws, t => by
    have ih := split_sum ws (t-1)
    by_cases ht : t=0 <;> simp only [cut,ht,ite_true,ite_false,List.sum_cons] at * <;> omega

def shortCells (n : ℕ) (ws : List ℕ) :=
  ∑ i : Fin (block n ws.length+1), ∑ j : Fin (i.val+1),
    cutWords (ws.take i.val) (radius i.val) j.val

def shortFactor {R : Type*} [CommSemiring R] (L : R) := (L+1)*(L+1)*((L+L+1+5)*4)

theorem short_cells_bound (n : ℕ) (ws : List ℕ) (L : ℕ) (len : ws.length≤L) (bits : ws.sum.size≤L) :
    shortCells n ws ≤ shortFactor L * 2^budgetBits n := by
  let h := block n ws.length
  let S := 2^budgetBits n
  let F := (L+L+1+5)*4
  have hh : h≤ws.length := min_le_left .. 
  have hw : h≤2*budgetBits n := min_le_right ..
  have one (i : Fin (h+1)) (j : Fin (i.val+1)) :
      cutWords (ws.take i.val) (radius i.val) j.val ≤ F*S := by
    have il : (ws.take i.val).length=i.val := by simp [List.length_take,min_eq_left (by omega : i.val≤ws.length)]
    have bs := congrArg List.sum (List.take_append_drop i.val ws)
    rw [List.sum_append] at bs
    have sc := split_sum (ws.take i.val) j.val
    have addr : (2*(cut j.val (ws.take i.val)).1.sum).size ≤ L+1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have lim := Nat.lt_size_self ws.sum
      have pow := Nat.pow_le_pow_right (n:=2) (by decide) bits
      omega
    have B := short_cut_cells n (ws.take i.val) j.val (by rw [il]; omega)
    rw [il] at B
    apply B.trans
    change (i.val+_+5)*4*S ≤ (L+L+1+5)*4*S
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have each (i : Fin (h+1)) : (∑ j : Fin (i.val+1), cutWords (ws.take i.val) (radius i.val) j.val) ≤ (L+1)*(F*S) := by
    have a := Finset.sum_le_sum (s:=Finset.univ) fun j _ => one i j
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    change (∑ j : Fin (i.val+1), cutWords (ws.take i.val) (radius i.val) j.val) ≤ (i.val+1)*(F*S) at a
    exact a.trans (Nat.mul_le_mul_right _ (by omega))
  have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  exact all.trans ((Nat.mul_le_mul_right ((L+1)*(F*S)) (by omega : h+1≤L+1)).trans_eq
    (by dsimp only [F,S,shortFactor]; ac_rfl))

end PESS.IntegerPhaseMemory
