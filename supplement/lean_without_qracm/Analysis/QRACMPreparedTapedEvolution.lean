import Analysis.QRACMPreparedTapedSearch

/-! Forward and reverse schedules on the same padded search register.
The two stage primitives operate on arbitrary coherent inputs. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedPivot WindowCappedTables WindowCappedHalves
open DenseAlgorithmTape SearchExecution SearchReindex

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

abbrev TapeRank := TapeAddress (q:=q) left right dl dr t ≃
  Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t))

private def tapeDiffuse (stage : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :
    State (TapeSearch (q:=q) left right dl dr t) := fun x =>
  if stage<x.2.1.val then NativeSearchReflection.reflection (TapeAddress (q:=q) left right dl dr t)
    (fun addr => v (x.1,x.2.1,addr)) x.2.2 else v x

omit [NeZero q] in
private theorem tapeDiffuse_twice (stage : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :
    tapeDiffuse left right dl dr t stage (tapeDiffuse left right dl dr t stage v) = v := by
  funext x
  by_cases h : stage<x.2.1.val
  · simp only [tapeDiffuse,h,ite_true,NativeSearchReflection.reflection_correct]
    exact congrFun (sourceReflect_twice uniformSource (fun a => v (x.1,x.2.1,a)) uniformSource_mass) x.2.2
  · simp [tapeDiffuse,h]

private theorem paddedTapeMarker_twice [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (stage : ℕ)
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    paddedTapeMarker left right dl dr t rank seeds stage (paddedTapeMarker left right dl dr t rank seeds stage v)=v := by
  rw [paddedTapeMarker_correct left right dl dr t rank seeds stage hl hr (wordName 1) (wordName 1),
    paddedTapeMarker_correct left right dl dr t rank seeds stage hl hr (wordName 1) (wordName 1),phaseFlip_twice]

/-- The selected word decoder phase and the uniform reflection both reverse
by running the same operations in the opposite order. -/
def paddedTapeUndoStage (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (stage : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) : State (TapeSearch (q:=q) left right dl dr t) :=
  paddedTapeMarker left right dl dr t rank seeds stage (tapeDiffuse left right dl dr t stage v)

theorem paddedTapeUndoStage_leftInverse [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (stage : ℕ) :
    Function.LeftInverse (paddedTapeUndoStage left right dl dr t rank seeds stage)
      (paddedTapeStage left right dl dr t rank seeds stage) := by
  intro v
  change paddedTapeMarker left right dl dr t rank seeds stage (tapeDiffuse left right dl dr t stage
    (tapeDiffuse left right dl dr t stage (paddedTapeMarker left right dl dr t rank seeds stage v))) = v
  rw [tapeDiffuse_twice,paddedTapeMarker_twice left right dl dr t rank seeds hl hr]

theorem paddedTapeUndoStage_rightInverse [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (stage : ℕ) :
    Function.RightInverse (paddedTapeUndoStage left right dl dr t rank seeds stage)
      (paddedTapeStage left right dl dr t rank seeds stage) := by
  intro v
  change tapeDiffuse left right dl dr t stage (paddedTapeMarker left right dl dr t rank seeds stage
    (paddedTapeMarker left right dl dr t rank seeds stage (tapeDiffuse left right dl dr t stage v))) = v
  rw [paddedTapeMarker_twice left right dl dr t rank seeds hl hr,tapeDiffuse_twice]

def paddedTapeStages (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t) :
    ℕ → State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t)
  | 0,v => v
  | k+1,v => paddedTapeStage left right dl dr t rank seeds k (paddedTapeStages rank seeds k v)

def paddedTapeUndoStages (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t) :
    ℕ → State (TapeSearch (q:=q) left right dl dr t) → State (TapeSearch (q:=q) left right dl dr t)
  | 0,v => v
  | k+1,v => paddedTapeUndoStages rank seeds k (paddedTapeUndoStage left right dl dr t rank seeds k v)

theorem paddedTapeUndoStages_inverse [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ) :
    Function.LeftInverse (paddedTapeUndoStages left right dl dr t rank seeds k)
      (paddedTapeStages left right dl dr t rank seeds k) ∧
    Function.RightInverse (paddedTapeUndoStages left right dl dr t rank seeds k)
      (paddedTapeStages left right dl dr t rank seeds k) := by
  induction k with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨lih,rih⟩ := ih
    constructor <;> intro v
    · simp only [paddedTapeUndoStages,paddedTapeStages]
      rw [paddedTapeUndoStage_leftInverse left right dl dr t rank seeds hl hr]
      exact lih v
    · simp only [paddedTapeUndoStages,paddedTapeStages]
      rw [rih,paddedTapeUndoStage_rightInverse left right dl dr t rank seeds hl hr]

end
end PESS.QRACMPrepared
