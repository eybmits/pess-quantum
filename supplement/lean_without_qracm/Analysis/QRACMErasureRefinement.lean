import Analysis.QRACMRepeatedRecovery

/-! Exact refinement of the coherent erasure circuit, with the mixed-radix
ranker absorbed into the logical address readers. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumHadamard SearchExecution QuantumAngleCircuit QuantumAngleWorkspace
open WindowCappedHalves WindowCappedTables DenseAlgorithmTape PaperWindowSearchCircuit PaperWindowTickets
open PaperWindowRecovery PaperWindowErasure PaperWindowValidated
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private local instance erasureBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t copies b : ℕ)
variable (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl≤left.length) (hr : dr≤right.length)
variable [Nonempty (TapeAddress (q:=q) left right dl dr t)]
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "Frame" => TapedRecoveryShape (q:=q) left right dl dr t copies b
local notation "order₀" => tapeAddressOrder (q:=q) left right dl dr t
local notation "rd₀" => rankedRead left right dl dr t order₀ b seeds

include hl hr in
theorem initialized_recovery [NeZero b] (v : State Frame)
    (w : State (Half q × ((Fin copies → TicketSpace Addr) × BitVec b)))
    (init : ∀ z (mask : BitVec b), (fun xs => v ((z,xs),mask.toFin)) =
      replicate (trialInit Addr) copies (fun xs => w (z,xs,mask)))
    (z : Half q) (mask : BitVec b) :
    (replicate (trialInit Addr) copies).inverse
      (fun ys => nativeTapedRecovery left right dl dr t copies b seeds v ((z,ys),mask.toFin)) =
      (fun ys => recovery rd₀ copies w (z,ys,mask)) := by
  let options := fun x : Half q × (Fin copies → TicketSpace Addr) =>
    fun j => readTapeTrial left right dl dr t order₀ b seeds x.1 (x.2 j)
  let fwd := forwardCopies left right dl dr t copies b order₀ seeds v
  let read := nativeTrialXor options fwd
  let U := searchCopies (rd₀ z) copies
  change (replicate (trialInit Addr) copies).inverse
    (fun ys => reverseCopies left right dl dr t copies b order₀ seeds read ((z,ys),mask.toFin)) =
      U.inverse (fun ys => U (fun xs => w (z,xs,mask ^^^ readTrials (rd₀ z) copies ys)) ys)
  rw [reverse_slice left right dl dr t copies b order₀ seeds hl hr]
  apply congrArg U.inverse
  funext ys
  have E : options (z,ys) = fun j => readOne (rd₀ z) (ys j) :=
    funext (fun j => read_rank left right dl dr t order₀ b seeds hl hr z (ys j))
  dsimp only [read]
  rw [nativeTrialXor_correct]
  simp only [E]
  let m := mask ^^^ readTrials (rd₀ z) copies ys
  change fwd ((z,ys),m.toFin) = U (fun xs => w (z,xs,m)) ys
  have H := forward_slice left right dl dr t copies b order₀ seeds hl hr v z m.toFin
  dsimp only at H
  rw [init z m,Unitary.inverse_apply] at H
  exact congrFun H ys

end
end PESS.QRACMPrepared
