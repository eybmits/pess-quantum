import Analysis.QRACMPreparedCleanRecovery

/-! The mixed-radix reader and the search phase use the same physical
address order. Relabel the logical decoder once, uniformly for every
sector, ticket, and copy. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution SearchReindex
open WindowCappedHalves WindowCappedTables DenseAlgorithmTape PaperWindowSearchCircuit PaperWindowTickets
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def physicalOrder {A : Type} [Fintype A] (rank : A ≃ Fin (Fintype.card A)) : A ≃ A :=
  (Fintype.equivFin A).trans rank.symm

private theorem mark_rank {A : Type} [Fintype A] [Nonempty A] (rank : A ≃ Fin (Fintype.card A))
    (p : A → Bool) : markWith rank p = searchMark (fun a => p (physicalOrder rank a)) := by
  funext x
  by_cases h : x.1.val < Fintype.card A <;>
    simp [markWith,searchMark,physicalOrder,decode,h]

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)
variable (rank : TapeRank (q:=q) left right dl dr t) (b : ℕ) (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl≤left.length) (hr : dr≤right.length)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]

def rankedRead (z : Half q) (a : TapeAddress (q:=q) left right dl dr t) :=
  tapedCheck left right dl dr t seeds (wordName b) (wordName b) (z,physicalOrder rank a)

include hl hr in
theorem read_rank (z : Half q) (j : TicketSpace (TapeAddress (q:=q) left right dl dr t)) :
    readTapeTrial left right dl dr t rank b seeds z j =
      readOne (rankedRead left right dl dr t rank b seeds z) j := by
  unfold readTapeTrial readOne accepted searchMark decode addressMark rankedRead
  by_cases hv : j.2.1.val < Fintype.card (TapeAddress (q:=q) left right dl dr t)
  · rw [dite_eq_left hv,ite_eq_left hv,dite_eq_left hv]
    simp only [physicalOrder,Equiv.trans_apply,Equiv.apply_symm_apply]
    by_cases htag : j.2.2=0
    · rw [ite_eq_left htag,readTapeAddress_correct left right dl dr t b seeds hl hr]
      cases tapedCheck left right dl dr t seeds (wordName b) (wordName b)
        (z,rank.symm ⟨j.2.1.val,hv⟩) <;> simp [htag]
    · simp [htag]
  · rw [dite_eq_right hv,ite_eq_right hv]
    simp

def trialInit (A : Type) [Fintype A] [Nonempty A] : Unitary (TicketSpace A) :=
  tensor ticketUniform (NativeSearchReflection.uniform A)

include hl hr in
theorem native_schedule (z : Half q) (v : State (TapeSearch (q:=q) left right dl dr t))
    (k : ℕ) (hk : k≤searchCap (TapeAddress (q:=q) left right dl dr t)) :
    (fun j => nativeTapeStages left right dl dr t rank seeds k v (z,j)) =
      scheduled (addressMark (rankedRead left right dl dr t rank b seeds z)) k
        ((trialInit _).inverse (fun j => v (z,j))) := by
  rw [nativeTapeStages_correct left right dl dr t rank seeds k hk]
  clear hk
  let p := addressMark (rankedRead left right dl dr t rank b seeds z)
  induction k with
  | zero =>
    exact ((trialInit _).apply_inverse (fun j => v (z,j))).symm
  | succ k ih =>
    funext j
    rw [paddedTapeStages,paddedTapeStage_correct left right dl dr t rank seeds k hl hr (wordName b) (wordName b),
      mark_rank,scheduled]
    let old := fun a => paddedTapeStages left right dl dr t rank seeds k v (z,j.1,a)
    change (if k<j.1.val then step uniformSource (searchMark p) old j.2 else old j.2) =
      (if k<j.1.val then grover p else Unitary.identity)
        (fun a => scheduled p k ((trialInit _).inverse (fun u => v (z,u))) (j.1,a)) j.2
    have e : old = fun a => scheduled p k ((trialInit _).inverse (fun u => v (z,u))) (j.1,a) :=
      funext (fun a => congrFun ih (j.1,a))
    rw [← e]
    split
    · rw [grover_step]
    · rfl

end
end PESS.QRACMPrepared
