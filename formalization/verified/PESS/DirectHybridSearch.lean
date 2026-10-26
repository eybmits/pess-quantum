module

public import PESS.DirectWordWidth
public import PESS.TableWordSearch

@[expose] public section

/-! The dense direct branch uses a literal clean word predicate at every search step. -/

namespace PESS.DirectHybridSearch

open CarryCore CompactBoxSplit CountingBitAdditive CountingBitSplit DirectBitRank
open QuantumAmplification QuantumCleanCircuit TableWordQuantum SearchExecution

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable [Nonempty (Right (radix program) i h)]
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

def code : CompactWordArithmetic.Code (DirectWordWidth.width program table.data.size) 2 :=
  DirectWordProgram.code (DirectWordWidth.width program table.data.size)
    (DirectWordSemantics.data program i h k hh hk table)

def domainPredicate (u : InputBox program × Right (radix program) i h) : Bool :=
  (DenseAlgorithmDirect.capturedRecoverPair (fixedSplit program i h k hh hk) id table u).isSome

def compiledMark (z : SearchBasis (InputBox program × Right (radix program) i h)) : Bool :=
  (((code program i h k hh hk table).code.eval
    (CompactWordPredicate.inputs (DirectWordWidth.width program table.data.size) z.1.val z.2.val))
    (code program i h k hh hk table).result).getLsbD 0

theorem rank_fits (z : SearchBasis (InputBox program × Right (radix program) i h)) :
    z.1.val < 2 ^ DirectWordWidth.width program table.data.size :=
  DirectWordWidth.padded_rank_fit program i h table.data.size z.1.val
    (z.1.isLt.trans_le (searchDimension_bounds (X := InputBox program × Right (radix program) i h)).2.le)

theorem tag_fits (z : SearchBasis (InputBox program × Right (radix program) i h)) :
    z.2.val < 2 ^ DirectWordWidth.width program table.data.size := by
  have hw := DirectWordWidth.width_large program table.data.size
  have hp : (2 : ℕ) ^ 2 ≤ 2 ^ DirectWordWidth.width program table.data.size :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact z.2.isLt.trans_le hp

theorem compiledMark_eq
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) :
    compiledMark program i h k hh hk table =
      SearchReindex.markWith (pairRank program i h) (domainPredicate program i h k hh hk table) := by
  funext z
  rw [compiledMark, code, DirectWordProgram.code_correct _ _ _
    (DirectWordWidth.ranges program i h k hh hk table z.1.val z.2.val
      (z.1.isLt.trans_le (searchDimension_bounds (X := InputBox program × Right (radix program) i h)).2.le) z.2.isLt)]
  rw [SearchReindex.markWith]
  split_ifs with hz
  · let u := (pairRank program i h).symm ⟨z.1.val, hz⟩
    have hu : (pairRank program i h u).val = z.1.val := by simp [u]
    have ht : (z.2.val = 0) ↔ z.2 = 0 := by
      constructor
      · intro he
        apply Fin.ext
        simpa only [Fin.val_zero] using he
      · rintro he
        rw [he]
        rfl
    have hs := DirectWordSemantics.predicate_pair program i h k hh hk table hmono u z.2.val
    simpa only [hu, ht, domainPredicate] using hs
  · rw [DirectWordProgram.predicate]
    have hh : ¬ z.1.val < (DirectWordSemantics.data program i h k hh hk table).size := hz
    simp only [hh, decide_false, Bool.false_and]

def frame (z : SearchBasis (InputBox program × Right (radix program) i h)) :
    Frame (DirectWordWidth.width program table.data.size) 2 1 Unit :=
  (CompactWordPredicate.inputs (DirectWordWidth.width program table.data.size) z.1.val z.2.val, (0, ()))

theorem frame_injective : Function.Injective (frame program i h table) := by
  intro x y he
  have hr := congrArg (fun z : Frame (DirectWordWidth.width program table.data.size) 2 1 Unit =>
    (z.1 CompactWordPredicate.rankRegister).toNat) he
  have ht := congrArg (fun z : Frame (DirectWordWidth.width program table.data.size) 2 1 Unit =>
    (z.1 CompactWordPredicate.tagRegister).toNat) he
  simp only [frame, CompactWordPredicate.inputs, CompactWordPredicate.rankRegister, Matrix.cons_val_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rank_fits program i h table x),
    Nat.mod_eq_of_lt (rank_fits program i h table y)] at hr
  simp only [frame, CompactWordPredicate.inputs, CompactWordPredicate.tagRegister, Matrix.cons_val_one,
    Matrix.cons_val_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tag_fits program i h table x),
    Nat.mod_eq_of_lt (tag_fits program i h table y)] at ht
  exact Prod.ext (Fin.ext hr) (Fin.ext ht)

def selected : Fin (code program i h k hh hk table).out × Fin (DirectWordWidth.width program table.data.size) :=
  ((code program i h k hh hk table).result,
    ⟨0, by have := DirectWordWidth.width_large program table.data.size; omega⟩)

noncomputable def phase (v : State (SearchBasis (InputBox program × Right (radix program) i h))) :
    State (SearchBasis (InputBox program × Right (radix program) i h)) :=
  TableWordPhase.logicalPhase (code program i h k hh hk table).code
    (selected program i h k hh hk table) (frame program i h table) v

theorem phase_correct
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (v : State (SearchBasis (InputBox program × Right (radix program) i h))) :
    phase program i h k hh hk table v =
      phaseFlip (SearchReindex.markWith (pairRank program i h) (domainPredicate program i h k hh hk table)) v := by
  rw [phase, TableWordPhase.logicalPhase_correct _ _ _ (frame_injective program i h table) (fun _ => rfl)]
  change phaseFlip (compiledMark program i h k hh hk table) v = _
  rw [compiledMark_eq program i h k hh hk table hmono]

theorem phase_executes
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (v : State (SearchBasis (InputBox program × Right (radix program) i h))) :
    let p := (code program i h k hh hk table).code
    let e := TableWordPhase.source p (frame program i h table)
    TableWordPhase.phase p (selected program i h k hh hk table) (embedState e v) =
      embedState e (phaseFlip (SearchReindex.markWith (pairRank program i h)
        (domainPredicate program i h k hh hk table)) v) := by
  dsimp only
  rw [TableWordPhase.phase_executes _ _ _ (frame_injective program i h table) (fun _ => rfl)]
  change embedState _ (phaseFlip (compiledMark program i h k hh hk table) v) = _
  rw [compiledMark_eq program i h k hh hk table hmono]

noncomputable def law
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) (j : ℕ) :
    DenseBin.Law (Option (InputBox program × Right (radix program) i h)) :=
  TableWordSearch.searchLaw (phase program i h k hh hk table) (pairRank program i h)
    (domainPredicate program i h k hh hk table) (phase_correct program i h k hh hk table hmono) j

theorem law_eq
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)) (j : ℕ) :
    law program i h k hh hk table hmono j =
      SearchTrace.searchLawAt (domainPredicate program i h k hh hk table) j :=
  TableWordSearch.searchLaw_eq _ _ _ _ j

end PESS.DirectHybridSearch
