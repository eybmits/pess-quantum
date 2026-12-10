import Analysis.QRACMPreparedMarkerPhase
import Analysis.QRACMPreparedCoherentTotal

/-! Compose the actual tagged phase words for the retained half-table tape.
Each term is active on its own half, seed index and address arm. -/
namespace PESS.QRACMPrepared

open QuantumAmplification TableWordPhase TableWordQuantum
open WindowCappedPivot WindowCappedTables WindowCappedHalves WindowCappedCoverage PaperWindowValidated
open DenseBin DenseAlgorithmTape
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]

private def controlledHalfFrame {X : Type} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (select : X → Option (HalfMarkerDomain ws d q)) (x : X) :
    Frame (halfMarkerWidth ws d q z) 4 1 (Fin 4 × X) :=
  let input := (select x).getD (0,Classical.choice (addressNonempty ws d q))
  (halfMarkerInputs ws d z input.1 input.2,(0,((if (select x).isSome then 0 else 1),x)))

/-- The selected fixed-table query has a native tagged-Z implementation;
unselected arms of the original coherent input remain untouched. -/
def controlledHalfMarkerPhase {X : Type} [Fintype X] (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (select : X → Option (HalfMarkerDomain ws d q)) (v : State X) : State X :=
  let D := halfMarkerCode (w:=halfMarkerWidth ws d q z) (q:=q) ws d z (0:Fin 4) 1 2 3
  logicalTaggedPhase D.code (D.ok,⟨0,Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width⟩)
    (controlledHalfFrame ws d z select) v

theorem controlledHalfMarkerPhase_correct {X : Type} [Fintype X] (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (hd : d≤ws.length) (select : X → Option (HalfMarkerDomain ws d q)) (v : State X) :
    controlledHalfMarkerPhase ws d z select v =
      phaseFlip (fun x => ((select x).bind (fun a => raw ws d q z a.1 a.2)).isSome) v := by
  have hinj : Function.Injective (controlledHalfFrame ws d z select) := by
    intro x y he
    exact congrArg (fun z => z.2.2.2) he
  unfold controlledHalfMarkerPhase
  rw [logicalTaggedPhase_correct _ _ _ hinj (fun _ => rfl)]
  congr 2
  funext x
  cases h : select x with
  | none => simp [controlledHalfFrame, marker, h]
  | some a =>
    simp only [controlledHalfFrame,marker,h,Option.isSome_some,ite_true,Option.getD_some,
      decide_true,Bool.and_true,Option.bind_some]
    exact halfMarkerInputs_flag ws d z a.1 a.2 hd

omit [NeZero q] in
private theorem checkedNone {A : Type} {w : ℕ} (f : A → ZMod q)
    (name : A → BitVec w) (r : ZMod q) : (check f name r none).isSome = false := rfl

variable (left right : List ℕ) (dl dr t : ℕ)

abbrev TapedMarkDomain := (Half q) × (Fin t × Addresses left right dl dr q)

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

/-- There are two fixed-seed phase words per retained tape position. -/
def tapedHalfMarker (seeds : Tape (Seeds left right dl dr) t)
    (v : State (TapedMarkDomain (q:=q) left right dl dr t)) : State (TapedMarkDomain (q:=q) left right dl dr t) :=
  (List.finRange t).foldl (fun u i =>
    controlledHalfMarkerPhase right dr (select seeds i).2 (rightSelect left right dl dr t i)
      (controlledHalfMarkerPhase left dl (select seeds i).1 (leftSelect left right dl dr t i) u)) v

/-- Pointwise refinement on the full two-half/tape address register. -/
theorem tapedHalfMarker_correct (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) {w : ℕ}
    (nl : ModularBranchLaw.Word left → BitVec w) (nr : ModularBranchLaw.Word right → BitVec w)
    (v : State (TapedMarkDomain (q:=q) left right dl dr t)) :
    tapedHalfMarker left right dl dr t seeds v =
      phaseFlip (fun x => (validated (key left q) (key right q) nl nr
        (readAt (lread left right dl dr q) seeds) (readAt (rread left right dl dr q) seeds) x.1 x.2).isSome) v := by
  funext x
  let E (u : State (TapedMarkDomain (q:=q) left right dl dr t)) (i : Fin t) :=
    controlledHalfMarkerPhase right dr (select seeds i).2 (rightSelect left right dl dr t i)
      (controlledHalfMarkerPhase left dl (select seeds i).1 (leftSelect left right dl dr t i) u)
  let mark : Bool := (validated (key left q) (key right q) nl nr
    (readAt (lread left right dl dr q) seeds) (readAt (rread left right dl dr q) seeds) x.1 x.2).isSome
  have hstep (i : Fin t) (u : State (TapedMarkDomain (q:=q) left right dl dr t)) :
      E u i x = if i=x.2.1 ∧ mark then -u x else u x := by
    dsimp only [E,mark]
    rw [controlledHalfMarkerPhase_correct _ _ _ hr,controlledHalfMarkerPhase_correct _ _ _ hl]
    rcases x with ⟨⟨side,r⟩,j,addr⟩
    cases side <;> cases addr with
    | inl a =>
      by_cases eq : i=j <;>
        simp [phaseFlip,leftSelect,rightSelect,validated,readAt,lread,rread,eq,eq_comm (a:=j),
          halfMarker_checked, checkedNone]
    | inr a =>
      by_cases eq : i=j <;>
        simp [phaseFlip,leftSelect,rightSelect,validated,readAt,lread,rread,eq,eq_comm (a:=j),
          halfMarker_checked, checkedNone]
  have fold (indices : List (Fin t)) (hn : indices.Nodup)
      (u : State (TapedMarkDomain (q:=q) left right dl dr t)) :
      (indices.foldl E u) x = if x.2.1 ∈ indices ∧ mark then -u x else u x := by
    induction indices generalizing u with
    | nil => simp
    | cons i is ih =>
      obtain ⟨notmem,nodup⟩ := List.nodup_cons.mp hn
      rw [List.foldl_cons,ih nodup,hstep]
      by_cases he : i=x.2.1 <;> cases h : mark <;> simp_all [eq_comm (a:=i)]
  change ((List.finRange t).foldl E v) x = if mark then -v x else v x
  rw [fold _ (List.nodup_finRange t)]
  simp


/-- Accounting for the native tagged word actually executed for one arm. -/
def controlledHalfMarkerCosts (ws : List ℕ) (d : ℕ) (z : Settings ws d) : ℕ × ℕ × ℕ :=
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let bit : Fin D.out × Fin w := (D.ok,⟨0,Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width⟩)
  (TableWordPhaseResources.tableReads D.code bit,
    TableWordPhaseResources.taggedNativeEvents D.code bit,TableWordPhaseResources.taggedActiveBits D.code bit)

/-- Scratch allocation for simultaneous storage of distinct stage layouts is
bounded by the sum. The sequential implementation can reuse this space. -/
def tapedHalfMarkerCosts (seeds : Tape (Seeds left right dl dr) t) : ℕ × ℕ × ℕ :=
  let lc := fun i : Fin t => controlledHalfMarkerCosts (q:=q) left dl (select seeds i).1
  let rc := fun i : Fin t => controlledHalfMarkerCosts (q:=q) right dr (select seeds i).2
  (∑ i, ((lc i).1 + (rc i).1),∑ i, ((lc i).2.1 + (rc i).2.1),∑ i, ((lc i).2.2 + (rc i).2.2))

def halfMarkerStepBound (ws : List ℕ) (d : ℕ) (z : Settings ws d) : ℕ :=
  44*ws.length + 26*((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length.log2+1)+50

omit [NeZero q] in
theorem controlledHalfMarkerCosts_bound (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    let C := controlledHalfMarkerCosts (q:=q) ws d z
    let w := halfMarkerWidth ws d q z
    let H := halfMarkerStepBound ws d z
    C.1 ≤ 4*H ∧ C.2.1 ≤ 4000*(H+5)*(w+1)^2*(H+1)+393 ∧
      C.2.2 ≤ 200*(H+5)*(w+1)^2*(H+1)+54 := by
  intro C w H
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let bit : Fin D.out × Fin w := (D.ok,⟨0,Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width⟩)
  have h : D.code.steps ≤ H := halfMarkerCode_steps ws d z (0:Fin 4) 1 2 3
  have ho : D.out+1 ≤ H+5 := by rw [D.code.registers_eq]; omega
  have hs : D.code.steps+1 ≤ H+1 := Nat.succ_le_succ h
  change TableWordPhaseResources.tableReads D.code bit ≤ 4*H ∧
    TableWordPhaseResources.taggedNativeEvents D.code bit ≤ 4000*(H+5)*(w+1)^2*(H+1)+393 ∧
    TableWordPhaseResources.taggedActiveBits D.code bit ≤ 200*(H+5)*(w+1)^2*(H+1)+54
  refine ⟨(TableWordPhaseResources.tableReads_bound _ _).trans (Nat.mul_le_mul_left 4 h),?_,?_⟩
  · apply (TableWordPhaseResources.taggedNativeEvents_bound _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4000 ho)) hs) 393
  · apply (TableWordPhaseResources.taggedActiveBits_bound _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 ho)) hs) 54

omit [NeZero q] in
theorem tapedHalfMarkerCosts_bound (seeds : Tape (Seeds left right dl dr) t) (h w : ℕ)
    (hl : ∀ i, halfMarkerStepBound left dl (select seeds i).1 ≤ h)
    (hr : ∀ i, halfMarkerStepBound right dr (select seeds i).2 ≤ h)
    (wl : ∀ i, halfMarkerWidth left dl q (select seeds i).1 ≤ w)
    (wr : ∀ i, halfMarkerWidth right dr q (select seeds i).2 ≤ w) :
    let C := tapedHalfMarkerCosts (q:=q) left right dl dr t seeds
    C.1 ≤ 8*t*h ∧ C.2.1 ≤ 2*t*(4000*(h+5)*(w+1)^2*(h+1)+393) ∧
      C.2.2 ≤ 2*t*(200*(h+5)*(w+1)^2*(h+1)+54) := by
  have arm (ws : List ℕ) (d : ℕ) (z : Settings ws d)
      (sh : halfMarkerStepBound ws d z ≤ h) (sw : halfMarkerWidth ws d q z ≤ w) :
      let C := controlledHalfMarkerCosts (q:=q) ws d z
      C.1 ≤ 4*h ∧ C.2.1 ≤ 4000*(h+5)*(w+1)^2*(h+1)+393 ∧
        C.2.2 ≤ 200*(h+5)*(w+1)^2*(h+1)+54 := by
    obtain ⟨a,b,c⟩ := controlledHalfMarkerCosts_bound (q:=q) ws d z
    exact ⟨a.trans (by gcongr), b.trans (by gcongr), c.trans (by gcongr)⟩
  have l (i : Fin t) := arm left dl (select seeds i).1 (hl i) (wl i)
  have r (i : Fin t) := arm right dr (select seeds i).2 (hr i) (wr i)
  dsimp only [tapedHalfMarkerCosts]
  constructor
  · calc
      _ ≤ ∑ _ : Fin t, (4*h+4*h) := Finset.sum_le_sum (fun i _ => Nat.add_le_add (l i).1 (r i).1)
      _ = _ := by simp; ring
  constructor
  · calc
      _ ≤ ∑ _ : Fin t, ((4000*(h+5)*(w+1)^2*(h+1)+393)+(4000*(h+5)*(w+1)^2*(h+1)+393)) :=
        Finset.sum_le_sum (fun i _ => Nat.add_le_add (l i).2.1 (r i).2.1)
      _ = _ := by simp; ring
  · calc
      _ ≤ ∑ _ : Fin t, ((200*(h+5)*(w+1)^2*(h+1)+54)+(200*(h+5)*(w+1)^2*(h+1)+54)) :=
        Finset.sum_le_sum (fun i _ => Nat.add_le_add (l i).2.2 (r i).2.2)
      _ = _ := by simp; ring

end
end PESS.QRACMPrepared
