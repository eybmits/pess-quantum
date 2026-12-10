import Analysis.QRACMPreparedTapedRecoveryMass

/-! Unitary realization of the native taped half recovery on arbitrary
coherent sectors, trial spaces and original-word registers. -/
namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation QuantumQFT QuantumAngleCircuit QuantumAngleWorkspace
open WindowCappedHalves WindowCappedTables DenseAlgorithmTape SearchExecution SearchReindex PaperWindowTickets

noncomputable section

set_option maxHeartbeats 1500000

private def stepLinear {X : Type} [Fintype X] (source : State X) (p : X → Bool) : State X →ₗ[ℂ] State X where
  toFun := step source p
  map_add' u v := by
    have h : phaseFlip p (u+v) = phaseFlip p u + phaseFlip p v := by
      funext x
      cases e : p x <;> simp [phaseFlip,e]
      ring
    simp only [step,h,sourceReflect_eq,overlap_add_right]
    funext x
    simp
    ring
  map_smul' c v := by
    have h : phaseFlip p (c • v) = c • phaseFlip p v := by
      funext x
      cases e : p x <;> simp [phaseFlip,e]
    simp only [step,h,sourceReflect_eq,overlap_smul_right]
    funext x
    simp
    ring

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

private def paddedTapeStageLinear [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ) :
    State (TapeSearch (q:=q) left right dl dr t) →ₗ[ℂ] State (TapeSearch (q:=q) left right dl dr t) where
  toFun := paddedTapeStage left right dl dr t rank seeds k
  map_add' u v := by
    funext x
    simp only [Pi.add_apply,paddedTapeStage_correct left right dl dr t rank seeds k hl hr (wordName 1) (wordName 1)]
    by_cases h : k<x.2.1.val
    · simp only [h,ite_true]
      let p := markWith rank (fun a => (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (x.1,a)).isSome)
      exact congrFun ((stepLinear uniformSource p).map_add (fun a => u (x.1,x.2.1,a)) (fun a => v (x.1,x.2.1,a))) x.2.2
    · simp [h]
  map_smul' c v := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,paddedTapeStage_correct left right dl dr t rank seeds k hl hr (wordName 1) (wordName 1)]
    by_cases h : k<x.2.1.val
    · simp only [h,ite_true]
      let p := markWith rank (fun a => (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (x.1,a)).isSome)
      exact congrFun ((stepLinear uniformSource p).map_smul c (fun a => v (x.1,x.2.1,a))) x.2.2
    · simp [h]

private def paddedTapeStagesLinear [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) :
    ℕ → (State (TapeSearch (q:=q) left right dl dr t) →ₗ[ℂ] State (TapeSearch (q:=q) left right dl dr t))
  | 0 => LinearMap.id
  | k+1 => (paddedTapeStageLinear left right dl dr t rank seeds hl hr k).comp
    (paddedTapeStagesLinear rank seeds hl hr k)

private theorem paddedTapeStagesLinear_eq [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :
    paddedTapeStagesLinear left right dl dr t rank seeds hl hr k v = paddedTapeStages left right dl dr t rank seeds k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [paddedTapeStagesLinear,LinearMap.comp_apply,ih,paddedTapeStages]
    rfl

/-- The measured physical schedule (before copying a word) on its entire
input space, with the same gate words in reverse order as its inverse. -/
def nativeTapeStagesUnitary [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ) (hk : k≤searchCap (TapeAddress (q:=q) left right dl dr t)) :
    Unitary (TapeSearch (q:=q) left right dl dr t) :=
  ofMassPreservingEquiv {
    toFun := nativeTapeStages left right dl dr t rank seeds k
    invFun := nativeTapeUndo left right dl dr t rank seeds k
    left_inv := by
      intro u
      rw [nativeTapeStages_correct left right dl dr t rank seeds k hk,
        nativeTapeUndo_correct left right dl dr t rank seeds k hk]
      exact (paddedTapeUndoStages_inverse left right dl dr t rank seeds hl hr k).1 u
    right_inv := by
      intro u
      rw [nativeTapeUndo_correct left right dl dr t rank seeds k hk,
        nativeTapeStages_correct left right dl dr t rank seeds k hk]
      exact (paddedTapeUndoStages_inverse left right dl dr t rank seeds hl hr k).2 u
    map_add' := by
      intro u v
      simp only [nativeTapeStages_correct left right dl dr t rank seeds k hk,
        ←paddedTapeStagesLinear_eq left right dl dr t rank seeds hl hr k]
      exact (paddedTapeStagesLinear left right dl dr t rank seeds hl hr k).map_add u v
    map_smul' := by
      intro c v
      simp only [RingHom.id_apply,nativeTapeStages_correct left right dl dr t rank seeds k hk,
        ←paddedTapeStagesLinear_eq left right dl dr t rank seeds hl hr k]
      exact (paddedTapeStagesLinear left right dl dr t rank seeds hl hr k).map_smul c v
  } (nativeTapeStages_mass left right dl dr t rank seeds hl hr k hk)


private def recoveryTrialLinear {copies b : ℕ} (i : Fin copies)
    (op : State (TapeSearch (q:=q) left right dl dr t) →ₗ[ℂ] State (TapeSearch (q:=q) left right dl dr t)) :
    State (TapedRecoveryShape (q:=q) left right dl dr t copies b) →ₗ[ℂ]
      State (TapedRecoveryShape (q:=q) left right dl dr t copies b) where
  toFun := tapedRecoveryTrial left right dl dr t i op
  map_add' u v := by
    funext x
    exact congrFun (op.map_add
      (fun a => u ((a.1,Function.update x.1.2 i a.2),x.2))
      (fun a => v ((a.1,Function.update x.1.2 i a.2),x.2))) (x.1.1,x.1.2 i)
  map_smul' c v := by
    funext x
    exact congrFun (op.map_smul c (fun a => v ((a.1,Function.update x.1.2 i a.2),x.2))) (x.1.1,x.1.2 i)

private def trialXorLinear {X : Type} [Fintype X] {copies b : ℕ} [NeZero b]
    (candidates : X → Fin copies → Option (BitVec b)) : State (X × Word b) →ₗ[ℂ] State (X × Word b) where
  toFun := nativeTrialXor candidates
  map_add' u v := by simp only [nativeTrialXor_correct]; rfl
  map_smul' c v := by simp only [nativeTrialXor_correct,RingHom.id_apply]; rfl

private def composeTrialForward {X I : Type} (f : I → State X →ₗ[ℂ] State X) :
    List I → State X →ₗ[ℂ] State X
  | [] => LinearMap.id
  | i::is => (composeTrialForward f is).comp (f i)

private theorem composeTrialForward_eval {X I : Type} (f : I → State X →ₗ[ℂ] State X)
    (is : List I) (v : State X) :
    composeTrialForward f is v = is.foldl (fun u i => f i u) v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simp only [composeTrialForward,LinearMap.comp_apply,List.foldl_cons,ih]

private def composeTrialReverse {X I : Type} (f : I → State X →ₗ[ℂ] State X) :
    List I → State X →ₗ[ℂ] State X
  | [] => LinearMap.id
  | i::is => (f i).comp (composeTrialReverse f is)

private theorem composeTrialReverse_eval {X I : Type} (f : I → State X →ₗ[ℂ] State X)
    (is : List I) (v : State X) :
    composeTrialReverse f is v = is.foldr (fun i u => f i u) v := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [composeTrialReverse,LinearMap.comp_apply,List.foldr_cons,ih]

private def nativeTapedRecoveryLinear [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) :
    State (TapedRecoveryShape (q:=q) left right dl dr t copies b) →ₗ[ℂ]
      State (TapedRecoveryShape (q:=q) left right dl dr t copies b) :=
  let rank := tapeAddressOrder (q:=q) left right dl dr t
  let k := searchCap (RecoveryAddress (q:=q) left right dl dr t)
  let U := nativeTapeStagesUnitary left right dl dr t rank seeds hl hr k (Nat.le_refl _)
  let runOne := fun i : Fin copies => recoveryTrialLinear (b:=b) left right dl dr t i U.toLinearEquiv.toLinearMap
  let undoOne := fun i : Fin copies => recoveryTrialLinear (b:=b) left right dl dr t i U.inverse.toLinearEquiv.toLinearMap
  let find := trialXorLinear (fun x : Half q × (Fin copies → TicketSpace (RecoveryAddress (q:=q) left right dl dr t)) =>
    fun j => readTapeTrial left right dl dr t rank b seeds x.1 (x.2 j))
  (composeTrialReverse undoOne (List.finRange copies)).comp ((find).comp (composeTrialForward runOne (List.finRange copies)))

private theorem nativeTapedRecoveryLinear_eq [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (v : State (TapedRecoveryShape (q:=q) left right dl dr t copies b)) :
    nativeTapedRecoveryLinear left right dl dr t copies b seeds hl hr v =
      nativeTapedRecovery left right dl dr t copies b seeds v := by
  simp only [nativeTapedRecoveryLinear,LinearMap.comp_apply,composeTrialReverse_eval,composeTrialForward_eval]
  rfl

/-- The complete native half recovery changes only the logical state by an
exact unitary, extending to arbitrary sector, mask and trial inputs. -/
def nativeTapedRecoveryUnitary [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) : Unitary (TapedRecoveryShape (q:=q) left right dl dr t copies b) :=
  ofMassPreservingEquiv {
    toFun := nativeTapedRecovery left right dl dr t copies b seeds
    invFun := nativeTapedRecovery left right dl dr t copies b seeds
    left_inv := nativeTapedRecovery_involutive left right dl dr t copies b seeds hl hr
    right_inv := nativeTapedRecovery_involutive left right dl dr t copies b seeds hl hr
    map_add' := by
      intro u v
      simp only [←nativeTapedRecoveryLinear_eq left right dl dr t copies b seeds hl hr]
      exact (nativeTapedRecoveryLinear left right dl dr t copies b seeds hl hr).map_add u v
    map_smul' := by
      intro c v
      simp only [RingHom.id_apply,←nativeTapedRecoveryLinear_eq left right dl dr t copies b seeds hl hr]
      exact (nativeTapedRecoveryLinear left right dl dr t copies b seeds hl hr).map_smul c v
  } (nativeTapedRecovery_mass left right dl dr t copies b seeds hl hr)

end
end PESS.QRACMPrepared
