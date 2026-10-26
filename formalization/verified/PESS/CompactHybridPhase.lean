module

public import PESS.CompactWordSearch
public import PESS.TableWordPhase

@[expose] public section

/-! Actual clean hybrid compute/Z/uncompute for the compact padded-search marker. -/

namespace PESS.CompactHybridPhase

open CarryCore CompactBoxSplit CompactWordPredicate
open QuantumAmplification QuantumCleanCircuit TableWordQuantum
open SearchExecution

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ)
variable [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

def frame (z : SearchBasis (Right d i h)) :
    Frame (CompactWordWidth.width (q := q) d i h table.data.size) 2 1 Unit :=
  (inputs (CompactWordWidth.width (q := q) d i h table.data.size) z.1.val z.2.val, (0, ()))

theorem rank_fits (z : SearchBasis (Right d i h)) :
    z.1.val < 2 ^ CompactWordWidth.width (q := q) d i h table.data.size := by
  apply CompactWordWidth.rank_fit
  have hz := z.1.isLt.trans_le (searchDimension_bounds (X := Right d i h)).2.le
  simpa only [KernelDomain.digitBox_card] using hz

theorem tag_fits (z : SearchBasis (Right d i h)) :
    z.2.val < 2 ^ CompactWordWidth.width (q := q) d i h table.data.size := by
  have hw := CompactWordWidth.width_large (q := q) d i h table.data.size
  have hp : (2 : ℕ) ^ 2 ≤ 2 ^ CompactWordWidth.width (q := q) d i h table.data.size :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact z.2.isLt.trans_le hp

theorem frame_injective : Function.Injective (frame (q := q) d i h table) := by
  intro x y he
  have hr := congrArg (fun z : Frame (CompactWordWidth.width (q := q) d i h table.data.size) 2 1 Unit =>
    (z.1 rankRegister).toNat) he
  have ht := congrArg (fun z : Frame (CompactWordWidth.width (q := q) d i h table.data.size) 2 1 Unit =>
    (z.1 tagRegister).toNat) he
  simp only [frame, inputs, rankRegister, Matrix.cons_val_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (rank_fits (q := q) d i h table x),
    Nat.mod_eq_of_lt (rank_fits (q := q) d i h table y)] at hr
  simp only [frame, inputs, tagRegister, Matrix.cons_val_one, Matrix.cons_val_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tag_fits (q := q) d i h table x),
    Nat.mod_eq_of_lt (tag_fits (q := q) d i h table y)] at ht
  exact Prod.ext (Fin.ext hr) (Fin.ext ht)

def selected (excluded : Option (Right d i h)) :
    Fin (code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).out ×
      Fin (CompactWordWidth.width (q := q) d i h table.data.size) :=
  ((code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).result,
    ⟨0, by have := CompactWordWidth.width_large (q := q) d i h table.data.size; omega⟩)

noncomputable def phase (excluded : Option (Right d i h))
    (v : State (SearchBasis (Right d i h))) : State (SearchBasis (Right d i h)) :=
  TableWordPhase.logicalPhase
    (code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).code
    (selected d a i h table target excluded) (frame (q := q) d i h table) v

/-- This action is literally the verified hybrid instruction sequence around one native Z. -/
theorem phase_correct (hd : ∀ j, 1 ≤ d j) (hh : 0 < h) (excluded : Option (Right d i h))
    (v : State (SearchBasis (Right d i h))) :
    phase d a i h table target excluded v =
      phaseFlip (SearchReindex.markWith (CompactRightRank.rank d i h)
        (CompactWordSearch.domainPredicate d a i h hh table target excluded)) v := by
  rw [phase, TableWordPhase.logicalPhase_correct _ _ _ (frame_injective (q := q) d i h table) (fun _ => rfl)]
  change phaseFlip (CompactWordSearch.compiledMark d a i h table target excluded) v = _
  rw [CompactWordSearch.compiledMark_eq d a i h hh table target hd excluded]

/-- Clean-subspace equality also retains every source, work, and result wire. -/
theorem phase_executes (hd : ∀ j, 1 ≤ d j) (hh : 0 < h) (excluded : Option (Right d i h))
    (v : State (SearchBasis (Right d i h))) :
    let p := (code d a i h table target (CompactWordSearch.excludedRanks d i h excluded)).code
    let e := TableWordPhase.source p (frame (q := q) d i h table)
    TableWordPhase.phase p (selected d a i h table target excluded) (embedState e v) =
      embedState e (phaseFlip (SearchReindex.markWith (CompactRightRank.rank d i h)
        (CompactWordSearch.domainPredicate d a i h hh table target excluded)) v) := by
  dsimp only
  rw [TableWordPhase.phase_executes _ _ _ (frame_injective (q := q) d i h table) (fun _ => rfl)]
  change embedState _ (phaseFlip (CompactWordSearch.compiledMark d a i h table target excluded) v) = _
  rw [CompactWordSearch.compiledMark_eq d a i h hh table target hd excluded]

end PESS.CompactHybridPhase
