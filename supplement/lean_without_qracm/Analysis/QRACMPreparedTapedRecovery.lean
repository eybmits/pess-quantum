import Analysis.QRACMPreparedTapedLaw
import Analysis.QRACMPreparedTrialXor

/-! Native capped search copies, first-word XOR and reverse search copies
on the full coherent recovery space. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open SearchExecution PaperWindowTickets QuantumAngleCircuit

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

abbrev RecoveryAddress := TapeAddress (q:=q) left right dl dr t

def nativeTapeUndo (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t) :
    ℕ → State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t)
  | 0,v => v
  | k+1,v => nativeTapeUndo rank seeds k (paddedTapeMarker left right dl dr t rank seeds k
      (nativeTicketDiffuse (nativeTicketWidth (RecoveryAddress (q:=q) left right dl dr t)) k v))

theorem nativeTapeUndo_correct (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (k : ℕ) (hk : k≤searchCap (RecoveryAddress (q:=q) left right dl dr t))
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    nativeTapeUndo left right dl dr t rank seeds k v = paddedTapeUndoStages left right dl dr t rank seeds k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    let A := RecoveryAddress (q:=q) left right dl dr t
    obtain ⟨ha,hb⟩ := nativeTicketWidth_dimensions A
    have hk' : k<2^nativeTicketWidth A := lt_of_lt_of_le hk hb
    simp only [nativeTapeUndo,paddedTapeUndoStages,ih (Nat.le_of_succ_le hk)]
    congr 1
    unfold paddedTapeUndoStage
    congr 1
    funext x
    rw [nativeTicketDiffuse_correct _ _ ha hb hk']
    change (if k<x.2.1.val then sourceReflect uniformSource (fun a => v (x.1,x.2.1,a)) x.2.2 else v x) =
      if k<x.2.1.val then NativeSearchReflection.reflection A (fun a => v (x.1,x.2.1,a)) x.2.2 else v x
    rw [NativeSearchReflection.reflection_correct]

abbrev TapedRecoveryShape (copies b : ℕ) :=
  ((Half q) × (Fin copies → TicketSpace (RecoveryAddress (q:=q) left right dl dr t))) × Word b

/-- Apply the exact stage to one selected trial and retain every other
trial and the original mask as coherent spectators. -/
def tapedRecoveryTrial {copies b : ℕ} (i : Fin copies)
    (op : State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t))
    (v : State (TapedRecoveryShape (q:=q) left right dl dr t copies b)) :
    State (TapedRecoveryShape (q:=q) left right dl dr t copies b) := fun x =>
  op (fun a => v ((a.1,Function.update x.1.2 i a.2),x.2)) (x.1.1,x.1.2 i)

omit [NeZero q] in
private theorem tapedRecoveryTrial_inverse {copies b : ℕ} (i : Fin copies)
    (op undo : State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t))
    (inverse : Function.LeftInverse undo op) :
    Function.LeftInverse (tapedRecoveryTrial (b:=b) left right dl dr t i undo)
      (tapedRecoveryTrial left right dl dr t i op) := by
  intro v
  funext x
  let source : State (TapeSearch (q:=q) left right dl dr t) := fun a => v ((a.1,Function.update x.1.2 i a.2),x.2)
  have he : (fun a : TapeSearch (q:=q) left right dl dr t =>
      tapedRecoveryTrial left right dl dr t i op v ((a.1,Function.update x.1.2 i a.2),x.2)) = op source := by
    funext a
    simp only [tapedRecoveryTrial,Function.update_self,Function.update_idem,source]
  unfold tapedRecoveryTrial
  change undo (fun a : TapeSearch (q:=q) left right dl dr t =>
      tapedRecoveryTrial left right dl dr t i op v ((a.1,Function.update x.1.2 i a.2),x.2)) (x.1.1,x.1.2 i) = v x
  rw [he,inverse source]
  simp [source,Function.update_eq_self]

private theorem fold_reverse_inverse {A I : Type} (f g : I → A → A)
    (h : ∀ i, Function.LeftInverse (g i) (f i)) (is : List I) :
    Function.LeftInverse (fun v => is.foldr g v) (fun v => is.foldl (fun w i => f i w) v) := by
  induction is with
  | nil => exact fun _ => rfl
  | cons i rest ih =>
    intro v
    simp only [Function.LeftInverse] at ih
    simp only [List.foldl_cons,List.foldr_cons]
    rw [ih (f i v),h i v]

private theorem fold_forward_inverse {A I : Type} (f g : I → A → A)
    (h : ∀ i, Function.LeftInverse (f i) (g i)) (is : List I) :
    Function.LeftInverse (fun v => is.foldl (fun w i => f i w) v) (fun v => is.foldr g v) := by
  induction is with
  | nil => exact fun _ => rfl
  | cons i rest ih =>
    intro v
    simp only [Function.LeftInverse] at ih
    simp only [List.foldl_cons,List.foldr_cons]
    rw [h i,ih v]

/-- The selected word XOR is conjugated by the same native search schedule
on all trials, traversed in reverse after copying the name. -/
def nativeTapedRecovery (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (v : State (TapedRecoveryShape (q:=q) left right dl dr t copies b)) :
    State (TapedRecoveryShape (q:=q) left right dl dr t copies b) :=
  let rank := tapeAddressOrder (q:=q) left right dl dr t
  let k := searchCap (RecoveryAddress (q:=q) left right dl dr t)
  let runOne := fun i : Fin copies => tapedRecoveryTrial (b:=b) left right dl dr t i
    (nativeTapeStages left right dl dr t rank seeds k)
  let undoOne := fun i : Fin copies => tapedRecoveryTrial (b:=b) left right dl dr t i
    (nativeTapeUndo left right dl dr t rank seeds k)
  let find := nativeTrialXor (fun x : Half q × (Fin copies → TicketSpace (RecoveryAddress (q:=q) left right dl dr t)) =>
    fun j => readTapeTrial left right dl dr t rank b seeds x.1 (x.2 j))
  (List.finRange copies).foldr undoOne (find ((List.finRange copies).foldl (fun v i => runOne i v) v))

theorem nativeTapedRecovery_involutive [Nonempty (RecoveryAddress (q:=q) left right dl dr t)]
    (copies b : ℕ) [NeZero b] (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) :
    Function.Involutive (nativeTapedRecovery (q:=q) left right dl dr t copies b seeds) := by
  let rank := tapeAddressOrder (q:=q) left right dl dr t
  let k := searchCap (RecoveryAddress (q:=q) left right dl dr t)
  let F := nativeTapeStages left right dl dr t rank seeds k
  let G := nativeTapeUndo left right dl dr t rank seeds k
  have fg : Function.LeftInverse F G := by
    intro v
    dsimp only [F,G]
    rw [nativeTapeUndo_correct left right dl dr t rank seeds k (Nat.le_refl _),
      nativeTapeStages_correct left right dl dr t rank seeds k (Nat.le_refl _)]
    exact (paddedTapeUndoStages_inverse left right dl dr t rank seeds hl hr k).2 v
  have gf : Function.LeftInverse G F := by
    intro v
    dsimp only [F,G]
    rw [nativeTapeStages_correct left right dl dr t rank seeds k (Nat.le_refl _),
      nativeTapeUndo_correct left right dl dr t rank seeds k (Nat.le_refl _)]
    exact (paddedTapeUndoStages_inverse left right dl dr t rank seeds hl hr k).1 v
  let a := fun i : Fin copies => tapedRecoveryTrial (b:=b) left right dl dr t i F
  let z := fun i : Fin copies => tapedRecoveryTrial (b:=b) left right dl dr t i G
  let order := List.finRange copies
  let forward := fun v => order.foldl (fun v i => a i v) v
  let reverse := fun v => order.foldr z v
  have bf : Function.LeftInverse reverse forward :=
    fold_reverse_inverse a z (fun i => tapedRecoveryTrial_inverse left right dl dr t i F G gf) order
  have fb : Function.LeftInverse forward reverse :=
    fold_forward_inverse a z (fun i => tapedRecoveryTrial_inverse left right dl dr t i G F fg) order
  let candidates (x : Half q × (Fin copies → TicketSpace (RecoveryAddress (q:=q) left right dl dr t))) :=
    fun j => readTapeTrial left right dl dr t rank b seeds x.1 (x.2 j)
  let find := nativeTrialXor candidates
  have hf : Function.Involutive find := nativeTrialXor_involutive candidates
  intro v
  change reverse (find (forward (reverse (find (forward v))))) = v
  rw [fb (find (forward v)),hf (forward v),bf v]

end
end PESS.QRACMPrepared
