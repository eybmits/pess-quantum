import Analysis.QRACMPreparedMarkerWord
import PESS.TableWordPhaseResources

/-! Native compute/phase/uncompute for the actual prepared half marker. -/
namespace PESS.QRACMPrepared

open TableWordPhase TableWordQuantum QuantumAmplification
open WindowCappedPivot

noncomputable section

set_option maxHeartbeats 1500000

variable {q : ℕ} [NeZero q]

abbrev HalfMarkerDomain (ws : List ℕ) (d q : ℕ) := ZMod q × Address ws d q

instance halfMarkerWidth_neZero (ws : List ℕ) (d q : ℕ) (z : Settings ws d) :
    NeZero (halfMarkerWidth ws d q z) :=
  ⟨(Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width).ne'⟩

private theorem halfMarkerInputs_injective (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    Function.Injective (fun x : HalfMarkerDomain ws d q => halfMarkerInputs ws d z x.1 x.2) := by
  intro x y he
  let w := halfMarkerWidth ws d q z
  have range := halfMarkerWidth_ranges ws d q z
  have residueFit (x : HalfMarkerDomain ws d q) : x.1.val < 2^w :=
    x.1.val_lt.trans_le ((Nat.le_add_left _ _).trans range.target.le)
  have liftFit (x : HalfMarkerDomain ws d q) : x.2.1.val < 2^w := by
    have hl := x.2.1.isLt
    have h := (Nat.div_le_self ws.sum q).trans_lt ((Nat.le_add_right ws.sum q).trans_lt range.target)
    exact (show x.2.1.val ≤ ws.sum/q by omega).trans_lt h
  have rowFit (x : HalfMarkerDomain ws d q) : x.2.2.1.val < 2^w := x.2.2.1.isLt.trans_le range.labels
  have rankFit (x : HalfMarkerDomain ws d q) : x.2.2.2.val < 2^w := x.2.2.2.isLt.trans_le range.ranks
  apply Prod.ext
  · apply ZMod.val_injective q
    have h := congrArg (fun f => BitVec.toNat (f (0:Fin 4))) he
    change (BitVec.ofNat w x.1.val).toNat = (BitVec.ofNat w y.1.val).toNat at h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (residueFit x), Nat.mod_eq_of_lt (residueFit y)] using h
  · apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun f => BitVec.toNat (f (1:Fin 4))) he
      change (BitVec.ofNat w x.2.1.val).toNat = (BitVec.ofNat w y.2.1.val).toNat at h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (liftFit x), Nat.mod_eq_of_lt (liftFit y)] using h
    · apply Prod.ext
      · apply Fin.ext
        have h := congrArg (fun f => BitVec.toNat (f (2:Fin 4))) he
        change (BitVec.ofNat w x.2.2.1.val).toNat = (BitVec.ofNat w y.2.2.1.val).toNat at h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rowFit x), Nat.mod_eq_of_lt (rowFit y)] using h
      · apply Fin.ext
        have h := congrArg (fun f => BitVec.toNat (f (3:Fin 4))) he
        change (BitVec.ofNat w x.2.2.2.val).toNat = (BitVec.ofNat w y.2.2.2.val).toNat at h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rankFit x), Nat.mod_eq_of_lt (rankFit y)] using h

def halfMarkerFrame (ws : List ℕ) (d : ℕ) (z : Settings ws d) (x : HalfMarkerDomain ws d q) :
    Frame (halfMarkerWidth ws d q z) 4 1 Unit := (halfMarkerInputs ws d z x.1 x.2,(0,()))

private theorem halfMarkerFrame_injective (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    Function.Injective (halfMarkerFrame (q:=q) ws d z) := by
  intro x y h
  exact halfMarkerInputs_injective ws d z (congrArg Prod.fst h)

/-- The actual native phase used for a fixed seed and side. -/
def halfMarkerPhase (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : State (HalfMarkerDomain ws d q)) : State (HalfMarkerDomain ws d q) :=
  let D := halfMarkerCode (w:=halfMarkerWidth ws d q z) (q:=q) ws d z (0:Fin 4) 1 2 3
  logicalPhase D.code (D.ok,⟨0,Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width⟩)
    (halfMarkerFrame ws d z) v

/-- The gate word is the same predicate as the prepared sampler's retained
half-table query on arbitrary coherent residues, lifts and rank addresses. -/
theorem halfMarkerPhase_executes (ws : List ℕ) (d : ℕ) (z : Settings ws d) (hd : d≤ws.length)
    (v : State (HalfMarkerDomain ws d q)) :
    halfMarkerPhase ws d z v = phaseFlip (fun x => (raw ws d q z x.1 x.2).isSome) v := by
  unfold halfMarkerPhase
  rw [logicalPhase_correct _ _ _ (halfMarkerFrame_injective ws d z) (fun _ => rfl)]
  congr 2
  funext x
  exact halfMarkerInputs_flag ws d z x.1 x.2 hd

omit [NeZero q] in
/-- Actual phase and read counters are bounded for the chosen width and all
fixed-seed inputs. `H` counts the complete arithmetic and table word. -/
theorem halfMarkerPhase_resources (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    let w := halfMarkerWidth ws d q z
    let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
    let selected : Fin D.out × Fin w := (D.ok,⟨0,Nat.zero_lt_of_lt (halfMarkerWidth_ranges ws d q z).width⟩)
    let H := 44*ws.length +
      26*((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length.log2+1)+50
    TableWordPhaseResources.tableReads D.code selected ≤ 4*H ∧
      TableWordPhaseResources.nativeEvents D.code selected ≤ 4000*(H+5)*(w+1)^2*(H+1)+5 ∧
      TableWordPhaseResources.activeBits D.code selected ≤ 200*(H+5)*(w+1)^2*(H+1)+2 := by
  intro w D selected H
  have h : D.code.steps ≤ H := halfMarkerCode_steps ws d z (0:Fin 4) 1 2 3
  have hOut : D.out ≤ 4+H := by
    rw [D.code.registers_eq]
    omega
  have ho : D.out+1 ≤ H+5 := by omega
  have hs : D.code.steps+1 ≤ H+1 := Nat.succ_le_succ h
  refine ⟨(TableWordPhaseResources.tableReads_bound _ _).trans (Nat.mul_le_mul_left 4 h),?_,?_⟩
  · apply (TableWordPhaseResources.nativeEvents_bound _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4000 ho)) hs) 5
  · apply (TableWordPhaseResources.activeBits_bound _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 ho)) hs) 2

end
end PESS.QRACMPrepared
