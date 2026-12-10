import Analysis.QRACMConcretePartnerWord
import PESS.DenseAlgorithmDictionaryCost

/-! Classical preparation of the immutable short-sample dictionary. The
sort and adjacent duplicate scan make the preparation linearithmic in
the measured tape length when address decoding and key computation are
charged separately. -/
namespace PESS.QRACMConcretePartnerPrep

open QRACMConcreteTable DenseAlgorithmTape SortedDictionary SortCost
open DenseAlgorithmBin DenseAlgorithmDictionaryCost QRACMDraw

noncomputable section

variable {A : Type} [DecidableEq A] (ws os : List ℕ)
variable (read : A → Option (Input ws os))

def outputs : {T : ℕ} → Tape (Option A) T → List (Input ws os)
  | 0, _ => []
  | _+1, (a, as) =>
    match a.bind read with
    | none => outputs as
    | some x => x :: outputs as

omit [DecidableEq A] in
theorem outputs_length {T : ℕ} (t : Tape (Option A) T) : (outputs ws os read t).length≤T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨a,as⟩ := t
    have h := ih as
    simp only [outputs]
    split
    · omega
    · simp only [List.length_cons]; omega

theorem outputs_sample {T : ℕ} (t : Tape (Option A) T) :
    (outputs ws os read t).toFinset = sampleInputs read (observed t) := by
  induction T with
  | zero => simp [outputs,sampleInputs,observed]
  | succ T ih =>
    obtain ⟨a,as⟩ := t
    simp only [outputs,sampleInputs,observed,Finset.biUnion_insert]
    have h := ih as
    unfold sampleInputs at h
    cases a.bind read <;> simp only [List.toFinset_cons,h,Finset.empty_union,
      Finset.singleton_union]

theorem sample_card {T : ℕ} (t : Tape (Option A) T) : (sampleInputs read (observed t)).card≤T := by
  rw [← outputs_sample ws os read t]
  exact (List.toFinset_card_le (l:=outputs ws os read t)).trans (outputs_length ws os read t)

private def unique {X : Type} [DecidableEq X] : List X → List X × ℕ
  | [] => ([],0)
  | [x] => ([x],1)
  | x::y::xs =>
    let tail := unique (y::xs)
    (if x=y then tail.1 else x::tail.1,tail.2+1)

private theorem unique_spec {X : Type} [LinearOrder X] (xs : List X) :
    (unique xs).2=xs.length ∧ (unique xs).1.length≤xs.length ∧
      (∀ x, x∈(unique xs).1 ↔ x∈xs) ∧
      (xs.Pairwise (·≤·) → (unique xs).1.Pairwise (·<·)) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    cases xs with
    | nil => simp [unique]
    | cons y ys =>
      obtain ⟨cost,len,mem,order⟩ := ih
      simp only [List.length_cons] at cost len
      by_cases h : x=y
      · subst x
        simp only [unique,List.length_cons,↓reduceIte]
        refine ⟨by omega,by omega,?_ ,fun hs => order (List.pairwise_cons.mp hs).2⟩
        intro z
        rw [mem]
        simp
      · simp only [unique,h,↓reduceIte,List.length_cons]
        refine ⟨by omega,by omega,?_ ,?_⟩
        · intro z
          simp [mem]
        · intro hs
          obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
          apply List.pairwise_cons.mpr
          refine ⟨?_,order tail⟩
          intro z hz
          have xy : x<y := lt_of_le_of_ne (head y (by simp)) h
          rcases List.mem_cons.mp ((mem z).mp hz) with rfl|hm
          · exact xy
          · exact xy.trans_le ((List.pairwise_cons.mp tail).1 z hm)

def prepare {T : ℕ} (t : Tape (Option A) T) : Prepared (Input ws os) × ℕ :=
  let decoded := outputs ws os read t
  let sorted := sortWithCost (fun x y => decide (x≤y)) decoded
  let distinct := unique sorted.1
  let table := prepareWithCost (key ws os) distinct.1
  (table.1,T+sorted.2+distinct.2+table.2+table.1.data.size)

/-- The executed list pipeline prepares exactly the same ordered table
and first collision as the set-based continuation. -/
theorem prepare_eq {T : ℕ} (t : Tape (Option A) T) :
    (prepare ws os read t).1 = prepareSample (key ws os) (sampleInputs read (observed t)) := by
  let xs := outputs ws os read t
  let ys := (sortWithCost (fun x y => decide (x≤y)) xs).1
  have hp : ys.Perm xs := by
    rw [show ys=xs.mergeSort (fun x y => decide (x≤y)) from sort_output ..]
    exact List.mergeSort_perm _ _
  have hs : ys.Pairwise (·≤·) := by
    rw [show ys=xs.mergeSort (fun x y => decide (x≤y)) from sort_output ..]
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun (x y : Input ws os) => decide (x≤y))
      (fun a b c ab bc => by simpa using le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      (fun a b => by simpa using le_total a b) xs
  have sets : ys.toFinset=xs.toFinset := by
    ext x
    simpa only [List.mem_toFinset] using (hp.mem_iff (a:=x))
  have canonical : (unique ys).1=(sampleInputs read (observed t)).sort (·≤·) := by
    obtain ⟨_,_,mem,order⟩ := unique_spec ys
    have sorted := order hs
    have hn : (unique ys).1.Nodup := sorted.imp (fun h => ne_of_lt h)
    have hsort := (List.toFinset_sort (r := (·≤·)) hn).mpr (sorted.imp (fun h => le_of_lt h))
    have he : (unique ys).1.toFinset=ys.toFinset := by
      ext x
      simp only [List.mem_toFinset,mem]
    rw [he,sets,outputs_sample ws os read t] at hsort
    exact hsort.symm
  change (prepareWithCost (key ws os) (unique ys).1).1=_
  rw [canonical,prepare_sample_output]

omit [DecidableEq A] in
/-- Tape traversal, adjacent duplicate removal, rank and key sorting, plus
one materialization per retained record. Each address read and each key
comparison is an explicit macro operation. -/
theorem prepare_work_bound {T : ℕ} (t : Tape (Option A) T) :
    (prepare ws os read t).2 ≤ 15*(T.log2+1)*T := by
  let xs := outputs ws os read t
  let ys := sortWithCost (fun x y => decide (x≤y)) xs
  let zs := unique ys.1
  have hxs : xs.length≤T := outputs_length ws os read t
  have hys : ys.1.length=xs.length := sort_length _ _
  have hzs : zs.1.length≤T := (unique_spec ys.1).2.1.trans (hys.trans_le hxs)
  have sort := sort_work_bound (fun (x y : Input ws os) => decide (x≤y)) xs
  have dictionary := prepare_work (key ws os) zs.1
  have output : ((prepareWithCost (key ws os) zs.1).1).data.size=zs.1.length := by
    rw [prepare_output,prepare_size]
  have log (l : ℕ) (hl : l≤T) : l.log2≤T.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) hl)
  have mx := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (log _ hxs) 1)) hxs
  have mz := Nat.mul_le_mul (Nat.mul_le_mul_left 7 (Nat.add_le_add_right (log _ hzs) 1)) hzs
  have one : T≤(T.log2+1)*T :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  change T+ys.2+zs.2+(prepareWithCost (key ws os) zs.1).2+
      (prepareWithCost (key ws os) zs.1).1.data.size ≤ _
  change ys.2≤_ at sort
  have uniq : zs.2=ys.1.length := (unique_spec ys.1).1
  nlinarith only [sort,dictionary,output,uniq,hys,hxs,hzs,mx,mz,one]


/-- The measured tape determines the instance of the captured predicate.
Its lookup never traverses the tape. -/
theorem predicate_budget {T n : ℕ} (t : Tape (Option A) T) (rank target : Fin n) :
    let S := sampleInputs read (observed t)
    let D := QRACMConcretePartnerWord.code ws os S rank target
    D.code.steps≤26*(T.log2+1)+13 ∧ D.code.capturedRecords≤T*(T.log2+2)+1 := by
  let S := sampleInputs read (observed t)
  have size : S.card≤T := sample_card ws os read t
  have lg : S.card.log2≤T.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) size)
  change (QRACMConcretePartnerWord.code ws os S rank target).code.steps≤26*(T.log2+1)+13 ∧
    (QRACMConcretePartnerWord.code ws os S rank target).code.capturedRecords≤T*(T.log2+2)+1
  simp only [QRACMConcretePartnerWord.code_steps,QRACMConcretePartnerWord.code_records]
  exact ⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul size (Nat.add_le_add_right lg 2)) 1⟩

end
end PESS.QRACMConcretePartnerPrep
