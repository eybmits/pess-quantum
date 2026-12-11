import Analysis.QRACMRankedTrials
import Analysis.QRACMTrialProduct

/-! Composition of the native search copies. Both directions act on the
full entangled register, including the mask left by the copy circuit. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution QuantumAngleCircuit
open WindowCappedHalves WindowCappedTables DenseAlgorithmTape PaperWindowSearchCircuit PaperWindowTickets
open QRACMTrialProduct
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private theorem product_cancel {X : Type} [Fintype X] (u v : Unitary X) (n : ℕ)
    (s : State (Fin n → X)) :
    replicate (u.inverse.comp v) n (replicate u n s) = replicate v n s := by
  rw [← replicate_comp]
  have e : u.comp (u.inverse.comp v) = v := by
    have ext : ∀ a b : Unitary X, (∀ x, a x = b x) → a=b := by
      rintro ⟨a,_⟩ ⟨b,_⟩ h
      have hab : a=b := LinearEquiv.ext h
      subst b
      rfl
    apply ext
    intro x
    exact congrArg v (u.inverse_apply x)
  rw [e]

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t copies b : ℕ)
variable (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl≤left.length) (hr : dr≤right.length)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "Frame" => TapedRecoveryShape (q:=q) left right dl dr t copies b
local notation "stage" => nativeTapeStages left right dl dr t rank seeds (searchCap Addr)
local notation "undo" => nativeTapeUndo left right dl dr t rank seeds (searchCap Addr)

def forwardCopies (v : State Frame) :=
  (List.finRange copies).foldl (fun w i => tapedRecoveryTrial left right dl dr t i stage w) v

def reverseCopies (v : State Frame) :=
  (List.finRange copies).foldr (fun i => tapedRecoveryTrial left right dl dr t i undo) v

include hl hr in
theorem copies_cancel (v : State Frame) :
    forwardCopies left right dl dr t copies b rank seeds
      (reverseCopies left right dl dr t copies b rank seeds v) = v := by
  let U := nativeTapeStagesUnitary left right dl dr t rank seeds hl hr (searchCap Addr) le_rfl
  have inv : Function.LeftInverse stage undo := U.apply_inverse
  have cancel (i : Fin copies) (w : State Frame) :
      tapedRecoveryTrial left right dl dr t i stage (tapedRecoveryTrial left right dl dr t i undo w) = w := by
    funext x
    let row : State (TapeSearch (q:=q) left right dl dr t) := fun a => w ((a.1,Function.update x.1.2 i a.2),x.2)
    have h : (fun a : TapeSearch (q:=q) left right dl dr t =>
        tapedRecoveryTrial left right dl dr t i undo w ((a.1,Function.update x.1.2 i a.2),x.2)) = undo row := by
      funext a
      simp only [tapedRecoveryTrial,Function.update_self,Function.update_idem,row]
    unfold tapedRecoveryTrial at *
    rw [h,inv row]
    simp [row,Function.update_eq_self]
  unfold forwardCopies reverseCopies
  induction List.finRange copies with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,List.foldl_cons,cancel,ih]

include hl hr in
theorem forward_slice (v : State Frame) (z : Half q) (word : Word b) :
    let rd := rankedRead left right dl dr t rank b seeds z
    let U := replicate (trialInit Addr) copies
    (fun xs => forwardCopies left right dl dr t copies b rank seeds v ((z,xs),word)) =
      searchCopies rd copies (U.inverse (fun xs => v ((z,xs),word))) := by
  intro rd U
  let unit := (trialInit Addr).inverse.comp (circuit (addressMark rd))
  have each (w : State Frame) (i : Fin copies) :
      (fun xs => tapedRecoveryTrial left right dl dr t i stage w ((z,xs),word)) =
        onIndex unit (fun xs => w ((z,xs),word)) i := by
    funext xs
    exact congrFun (native_schedule left right dl dr t rank b seeds hl hr z
      (fun a => w ((a.1,Function.update xs i a.2),word)) (searchCap Addr) le_rfl) (xs i)
  have loop (is : List (Fin copies)) (w : State Frame) :
      (fun xs => is.foldl (fun u i => tapedRecoveryTrial left right dl dr t i stage u) w ((z,xs),word)) =
        is.foldl (onIndex unit) (fun xs => w ((z,xs),word)) := by
    induction is generalizing w with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons,List.foldl_cons,ih,each]
  unfold forwardCopies
  rw [loop,fold_copies]
  let s := fun xs => v ((z,xs),word)
  have h := product_cancel (trialInit Addr) (circuit (addressMark rd)) copies (U.inverse s)
  change replicate unit copies (U (U.inverse s)) = _ at h
  rw [U.apply_inverse] at h
  exact h

include hl hr in
theorem reverse_slice (v : State Frame) (z : Half q) (word : Word b) :
    let rd := rankedRead left right dl dr t rank b seeds z
    let U := replicate (trialInit Addr) copies
    U.inverse (fun xs => reverseCopies left right dl dr t copies b rank seeds v ((z,xs),word)) =
      (searchCopies rd copies).inverse (fun xs => v ((z,xs),word)) := by
  intro rd U
  apply (searchCopies rd copies).toLinearEquiv.injective
  change searchCopies rd copies _ = searchCopies rd copies ((searchCopies rd copies).inverse _)
  rw [Unitary.apply_inverse]
  have h := forward_slice left right dl dr t copies b rank seeds hl hr
    (reverseCopies left right dl dr t copies b rank seeds v) z word
  rw [copies_cancel left right dl dr t copies b rank seeds hl hr] at h
  exact h.symm

end
end PESS.QRACMPrepared
