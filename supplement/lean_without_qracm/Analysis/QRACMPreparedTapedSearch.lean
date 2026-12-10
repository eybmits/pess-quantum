import Analysis.QRACMPreparedTapedMarker

/-! Lift the concrete tape marker to the padded search index and coherent
iteration ticket. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedPivot WindowCappedTables WindowCappedHalves
open WindowCappedCoverage PaperWindowValidated DenseAlgorithmTape SearchExecution SearchReindex

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

private def leftSelect (i : Fin t) (x : TapedMarkDomain (q:=q) left right dl dr t) :
    Option (HalfMarkerDomain left dl q) :=
  match x.2.2 with
  | .inl a => if x.1.1 = false ∧ x.2.1=i then some (x.1.2,a) else none
  | .inr _ => none

private def rightSelect (i : Fin t) (x : TapedMarkDomain (q:=q) left right dl dr t) :
    Option (HalfMarkerDomain right dr q) :=
  match x.2.2 with
  | .inl _ => none
  | .inr a => if x.1.1 = true ∧ x.2.1=i then some (x.1.2,a) else none

/-- Use the same native tagged word with a padded or otherwise inactive
address encoded as `none`. The rest of the state is carried through. -/
def tapedHalfMarkerOn {X : Type} [Fintype X] (seeds : Tape (Seeds left right dl dr) t)
    (project : X → Option (TapedMarkDomain (q:=q) left right dl dr t)) (v : State X) : State X :=
  (List.finRange t).foldl (fun u i =>
    controlledHalfMarkerPhase right dr (select seeds i).2 (fun x => (project x).bind (rightSelect left right dl dr t i))
      (controlledHalfMarkerPhase left dl (select seeds i).1 (fun x => (project x).bind (leftSelect left right dl dr t i)) u)) v

def tapedCheck {w : ℕ} (seeds : Tape (Seeds left right dl dr) t)
    (nl : ModularBranchLaw.Word left → BitVec w) (nr : ModularBranchLaw.Word right → BitVec w)
    (x : TapedMarkDomain (q:=q) left right dl dr t) :=
  validated (key left q) (key right q) nl nr (readAt (lread left right dl dr q) seeds)
    (readAt (rread left right dl dr q) seeds) x.1 x.2

theorem tapedHalfMarkerOn_correct {X : Type} [Fintype X] (seeds : Tape (Seeds left right dl dr) t)
    (project : X → Option (TapedMarkDomain (q:=q) left right dl dr t))
    (hl : dl≤left.length) (hr : dr≤right.length) {w : ℕ}
    (nl : ModularBranchLaw.Word left → BitVec w) (nr : ModularBranchLaw.Word right → BitVec w) (v : State X) :
    tapedHalfMarkerOn left right dl dr t seeds project v =
      phaseFlip (fun x => ((project x).bind (tapedCheck left right dl dr t seeds nl nr)).isSome) v := by
  let E (u : State X) (i : Fin t) :=
    controlledHalfMarkerPhase right dr (select seeds i).2 (fun x => (project x).bind (rightSelect left right dl dr t i))
      (controlledHalfMarkerPhase left dl (select seeds i).1 (fun x => (project x).bind (leftSelect left right dl dr t i)) u)
  let F (u : State (TapedMarkDomain (q:=q) left right dl dr t)) (i : Fin t) :=
    controlledHalfMarkerPhase right dr (select seeds i).2 (rightSelect left right dl dr t i)
      (controlledHalfMarkerPhase left dl (select seeds i).1 (leftSelect left right dl dr t i) u)
  funext x
  cases h : project x with
  | none =>
    have fold (indices : List (Fin t)) (u : State X) : (indices.foldl E u) x = u x := by
      induction indices generalizing u with
      | nil => rfl
      | cons i is ih =>
        rw [List.foldl_cons,ih]
        dsimp only [E]
        rw [controlledHalfMarkerPhase_correct _ _ _ hr,controlledHalfMarkerPhase_correct _ _ _ hl]
        simp [phaseFlip,h]
    change ((List.finRange t).foldl E v) x = _
    rw [fold]
    simp [phaseFlip,h]
  | some a =>
    have fold (indices : List (Fin t)) (u : State X)
        (u' : State (TapedMarkDomain (q:=q) left right dl dr t)) (eq : u x = u' a) :
        (indices.foldl E u) x = (indices.foldl F u') a := by
      induction indices generalizing u u' with
      | nil => exact eq
      | cons i is ih =>
        rw [List.foldl_cons,List.foldl_cons]
        apply ih
        dsimp only [E,F]
        rw [controlledHalfMarkerPhase_correct _ _ _ hr,controlledHalfMarkerPhase_correct _ _ _ hl,
          controlledHalfMarkerPhase_correct _ _ _ hr,controlledHalfMarkerPhase_correct _ _ _ hl]
        simp [phaseFlip,h,eq]
    change ((List.finRange t).foldl E v) x = _
    rw [fold _ v (fun _ => v x) rfl]
    change tapedHalfMarker left right dl dr t seeds (fun _ => v x) a = _
    rw [tapedHalfMarker_correct _ _ _ _ _ _ hl hr nl nr]
    simp [phaseFlip,h,tapedCheck]

abbrev TapeAddress := Fin t × Addresses left right dl dr q
abbrev TapeSearch := (Half q) × PaperWindowTickets.TicketSpace (TapeAddress (q:=q) left right dl dr t)


abbrev halfAddressCount (ws : List ℕ) (d q : ℕ) := (ws.sum/q+1) *
  ((4000*SmallSchedule.w ws d) * PivotAccess.correctionCap d 0 (SmallSchedule.w ws d))

def halfAddressOrder (ws : List ℕ) (d q : ℕ) : Address ws d q ≃ Fin (halfAddressCount ws d q) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The actual index order uses products of the public register counts and
concatenates the two address arms. It has a division-and-remainder inverse. -/
def tapeAddressOrder : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)) :=
  let arms := (Equiv.sumCongr (halfAddressOrder left dl q) (halfAddressOrder right dr q)).trans finSumFinEquiv
  ((Equiv.prodCongr (Equiv.refl (Fin t)) arms).trans finProdFinEquiv).trans
    (finCongr (by simp [TapeAddress,Addresses,Address,PivotAccess.SmallAddress,halfAddressCount,
      Fintype.card_prod]))

private def paddedTapeProjection (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t))) (stage : ℕ)
    (x : TapeSearch (q:=q) left right dl dr t) : Option (TapedMarkDomain (q:=q) left right dl dr t) :=
  if h : x.2.2.1.val < Fintype.card (TapeAddress (q:=q) left right dl dr t) then
    if stage<x.2.1.val ∧ x.2.2.2=0 then some (x.1,rank.symm ⟨x.2.2.1.val,h⟩) else none
  else none

/-- The guarded tape marker is well-defined on every padded ticket state. -/
def paddedTapeMarker (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)))
    (seeds : Tape (Seeds left right dl dr) t) (stage : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :=
  tapedHalfMarkerOn left right dl dr t seeds (paddedTapeProjection left right dl dr t rank stage) v

theorem paddedTapeMarker_correct (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)))
    [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (stage : ℕ) (hl : dl≤left.length) (hr : dr≤right.length) {w : ℕ}
    (nl : ModularBranchLaw.Word left → BitVec w) (nr : ModularBranchLaw.Word right → BitVec w)
    (v : State (TapeSearch (q:=q) left right dl dr t)) :
    paddedTapeMarker left right dl dr t rank seeds stage v = phaseFlip (fun x =>
      decide (stage<x.2.1.val) && markWith rank (fun a => (tapedCheck left right dl dr t seeds nl nr (x.1,a)).isSome) x.2.2) v := by
  rw [paddedTapeMarker,tapedHalfMarkerOn_correct _ _ _ _ _ _ _ hl hr nl nr]
  congr 2
  funext x
  unfold paddedTapeProjection markWith
  by_cases h : x.2.2.1.val < Fintype.card (TapeAddress (q:=q) left right dl dr t)
  · rw [dite_eq_left h,dite_eq_left h]
    by_cases s : stage<x.2.1.val <;> by_cases g : x.2.2.2=0 <;> simp [s,g]
  · rw [dite_eq_right h,dite_eq_right h]
    simp


/-- The selected tape arm and the uniform reflection both act on the padded
search register, with the original sector and ticket retained. -/
def paddedTapeStage (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)))
    (seeds : Tape (Seeds left right dl dr) t) (stage : ℕ) (v : State (TapeSearch (q:=q) left right dl dr t)) :
    State (TapeSearch (q:=q) left right dl dr t) :=
  let marked := paddedTapeMarker left right dl dr t rank seeds stage v
  fun x => if stage<x.2.1.val then NativeSearchReflection.reflection (TapeAddress (q:=q) left right dl dr t)
    (fun addr => marked (x.1,x.2.1,addr)) x.2.2 else marked x

theorem paddedTapeStage_correct (rank : TapeAddress (q:=q) left right dl dr t ≃
    Fin (Fintype.card (TapeAddress (q:=q) left right dl dr t)))
    [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (stage : ℕ) (hl : dl≤left.length) (hr : dr≤right.length) {w : ℕ}
    (nl : ModularBranchLaw.Word left → BitVec w) (nr : ModularBranchLaw.Word right → BitVec w)
    (v : State (TapeSearch (q:=q) left right dl dr t)) (x : TapeSearch (q:=q) left right dl dr t) :
    paddedTapeStage left right dl dr t rank seeds stage v x =
      if stage<x.2.1.val then step uniformSource
        (markWith rank (fun a => (tapedCheck left right dl dr t seeds nl nr (x.1,a)).isSome))
        (fun addr => v (x.1,x.2.1,addr)) x.2.2 else v x := by
  unfold paddedTapeStage
  rw [paddedTapeMarker_correct _ _ _ _ _ _ _ _ hl hr nl nr]
  by_cases h : stage<x.2.1.val
  · simp only [h,ite_true,NativeSearchReflection.reflection_correct]
    congr 1
    funext a
    simp [phaseFlip,h]
  · simp [phaseFlip,h]

end
end PESS.QRACMPrepared
