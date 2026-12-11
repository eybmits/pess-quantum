import Analysis.QRACMPhysicalPreparation

/-! Amplification with the physical flag on the native joint state. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleCircuit
open QuantumAngleEncoding QuantumAngleWorkspace QuantumPaddedExecution QuantumSourceCircuit
open WindowCappedPivot WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open PaperWindowSearchCircuit PaperWindowTickets PaperWindowRecovery PaperWindowErasure PaperWindowValidated
open PaperWindowHalves QuantumHadamard
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private local instance ampStateBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

/-- A flag-respecting embedding commutes with every round. Outside the
image both the phase-flipped iterate and the reflected iterate are zero. -/
theorem amplify_embed {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y) (he : Function.Injective e)
    (source : State X) (mark : X → Bool) (physical : Y → Bool)
    (agree : ∀ x, physical (e x) = mark x) (j : ℕ) :
    run (embedState e source) physical j = embedState e (run source mark j) := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,run,ih]
    let v := run source mark j
    let s := Finset.univ.image e
    let f := fun y => star (embedState e source y) * phaseFlip physical (embedState e v) y
    have ov : overlap (embedState e source) (phaseFlip physical (embedState e v)) =
        overlap source (phaseFlip mark v) := by
      have total : ∑ y ∈ s, f y = ∑ y, f y := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have out : ∀ x, e x ≠ y := fun x hx => hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩)
        simp [f,embedState_outside e source y out]
      change (∑ y, f y) = _
      rw [← total, Finset.sum_image (fun x _ y _ h => he h)]
      simp only [f,overlap,phaseFlip,embedState_apply e he,agree]
    funext y
    change sourceReflect (embedState e source) (phaseFlip physical (embedState e v)) y =
      embedState e (step source mark v) y
    rw [sourceReflect,ov]
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h
      simp only [step,sourceReflect,phaseFlip,embedState_apply e he,agree]
    · have out := not_exists.mp h
      simp [phaseFlip,embedState_outside e _ y out]

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t ell n r : ℕ) (hq : q ≤ 2^n)
local notation "Addr" => TapeAddress (q:=q) left right dl dr t
local notation "bits₀" => (left.length+right.length)
local notation "copies₀" => (20*(ell+1))
local notation "Work" => RecoveryWorkspace Addr ell bits₀

variable [Nonempty (TapeAddress (q:=q) left right dl dr t)] [NeZero (left.length+right.length)]
variable (seeds : Tape (Seeds left right dl dr) t)
variable (hl : dl ≤ left.length) (hr : dr ≤ right.length)
variable (k p B : ℕ)
local notation "time₀" => coherentTimeBits n k
local notation "source₀" => jointNativeCleanSource (q:=q) left right dl dr t time₀ n r ell
local notation "before₀" => physicalBefore left right dl dr t seeds hl hr ell time₀ n r hq
local notation "scale₀" => (r+(bits₀+3))
local notation "run₀" => jointPreparedInitialized left right dl dr t copies₀ bits₀ time₀ n r seeds hl hr hq p scale₀ B


/-- For every stopping ticket, including guesses with no success guarantee,
the physical flag and prepared state reproduce the analyzed iterate exactly. -/
theorem jointAmplification_eq_embed (j : ℕ) :
    run (run₀ source₀) (fun x => x.1.2.2) j =
      embedState (loadedColumn left right dl dr t ell n r k p)
        (run (rotatedFrequency left right p r B (paddedNativeForward n k before₀)) flag j) := by
  rw [jointPreparedInitialized_eq_embed]
  exact amplify_embed _ (loadedColumn_injective left right dl dr t ell n r k p)
    _ _ _ (fun _ => rfl) j

end
end PESS.QRACMPrepared
