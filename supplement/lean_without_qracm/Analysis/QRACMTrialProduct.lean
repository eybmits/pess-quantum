import Historical.WindowSearchCircuit

/-! A sequence of single-trial operations on the entire tensor product,
including arbitrary entangled inputs. -/
namespace PESS.QRACMTrialProduct
open QuantumAmplification QuantumPreparation QuantumHadamard PaperWindowSearchCircuit
noncomputable section

variable {X : Type} [Fintype X]

def onIndex {n : ℕ} (u : Unitary X) (v : State (Fin n → X)) (i : Fin n) : State (Fin n → X) :=
  fun x => u (fun z => v (Function.update x i z)) (x i)

omit [Fintype X] in
private theorem update_tail {n : ℕ} (x : X) (xs : Fin n → X) (i : Fin n) (z : X) :
    Function.update (Fin.cons x xs : Fin (n+1) → X) i.succ z =
      Fin.cons x (Function.update xs i z) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),Fin.cons_zero,Fin.cons_zero]
  | succ j =>
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne,h]

omit [Fintype X] in
private theorem update_head {n : ℕ} (x : X) (xs : Fin n → X) (z : X) :
    Function.update (Fin.cons x xs : Fin (n+1) → X) 0 z = Fin.cons z xs := by
  funext j
  cases j using Fin.cases <;> simp

private theorem fold_tail {n : ℕ} (u : Unitary X) (v : State (Fin (n+1) → X))
    (xs : List (Fin n)) (x : X) :
    (fun ys => (xs.map Fin.succ).foldl (onIndex u) v (Fin.cons x ys)) =
      xs.foldl (onIndex u) (fun ys => v (Fin.cons x ys)) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    simp only [onIndex,update_tail,Fin.cons_succ]
    rfl

theorem fold_copies (u : Unitary X) (n : ℕ) (v : State (Fin n → X)) :
    (List.finRange n).foldl (onIndex u) v = replicate u n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    obtain ⟨⟨y,ys⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => X)).surjective x
    rw [List.finRange_succ,List.foldl_cons,replicate,reindex_apply,Equiv.symm_apply_apply]
    change (fun zs => ((List.finRange n).map Fin.succ).foldl (onIndex u) (onIndex u v 0)
        (Fin.cons y zs)) ys = _
    rw [fold_tail,ih]
    change _ = replicate u n (fun zs => u (fun z => v (Fin.cons z zs)) y) ys
    simp only [onIndex,update_head,Fin.cons_zero]

private def productState {n : ℕ} (f : Fin n → State X) : State (Fin n → X) :=
  fun x => ∏ i, f i (x i)

private theorem product_action (u : Unitary X) {n : ℕ} (f : Fin n → State X) :
    replicate u n (productState f) = productState (fun i => u (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have h (g : Fin (n+1) → State X) :
        (fun xy => productState g (e xy)) = separate (g 0) (productState (fun i => g i.succ)) := by
      funext xy
      simp [productState,e,Fin.prod_univ_succ,Fin.consEquiv,separate]
    funext x
    change tensor u (replicate u n) (fun xy => productState f (e xy)) (e.symm x) = _
    rw [h,tensor_apply,ih,← h (fun i => u (f i))]
    exact congrArg _ (e.apply_symm_apply x)

theorem replicate_comp (u v : Unitary X) (n : ℕ) (s : State (Fin n → X)) :
    replicate (u.comp v) n s = replicate v n (replicate u n s) := by
  classical
  have expand : s = ∑ x, s x • productState (fun i => ket (x i)) := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · simp [productState,ket]
    · intro x _ h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      have e : productState (fun j => ket (x j)) y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,Ne.symm hi])
      simp [e]
    · simp
  rw [expand]
  simp only [map_sum,map_smul,product_action]
  rfl

end
end PESS.QRACMTrialProduct
