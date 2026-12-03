module

public import PESS.BinWordPredicateResources
public import PESS.TableWordSearch

@[expose] public section

/-!
# The dense bin predicate executed as a clean hybrid quantum phase

The binary rank and two-bit tag are literal coordinates. Each phase calls
the complete finite-word decoder/key/lookup/recovery program, the fixed
native tag phase, and the same cleanup program. Its measured search law is
exactly the previously analyzed rank-search law.
-/

namespace PESS.BinHybridSearch

open CountingBitAdditive CountingBox CountingEncoding SortedDictionary
open QuantumAmplification QuantumPaddedExecution SearchExecution SearchReindex
open TableWordQuantum TableWordPhase

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

theorem sourceDimension_pow (k : ℕ) : sourceDimension (2 ^ k) = 2 ^ k := by
  cases k with
  | zero => simp [sourceDimension]
  | succ k =>
    have hp : 0 < 2 ^ k := by positivity
    have hz : 2 ^ (k + 1) - 1 ≠ 0 := by rw [pow_succ]; omega
    have hl : (2 ^ (k + 1) - 1).log2 = k := by
      apply (Nat.log2_eq_iff hz).mpr
      rw [pow_succ]
      constructor <;> omega
    have hn : 2 ^ (k + 1) ≠ 1 := by rw [pow_succ]; omega
    simp [sourceDimension, hn, hl]

theorem sourceDimension_idempotent (b : ℕ) : sourceDimension (sourceDimension b) = sourceDimension b := by
  obtain ⟨k, hk⟩ := sourceDimension_power_two b
  rw [hk, sourceDimension_pow]

variable {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) {r : ZMod p}
variable (C : Certified (reduced p program) r) (table : Prepared C.ranked.Rank)
variable (captured : FixedPredicateExecution.CapturedDictionary program C table)

theorem search_dimension : searchDimension C.ranked.Rank = sourceDimension C.table.size := by
  unfold searchDimension DenseAlgorithmRanked.Ranked.Rank
  rw [Fintype.card_fin]
  exact sourceDimension_idempotent C.table.size

def literalRank (x : SearchBasis C.ranked.Rank) : C.ranked.Rank :=
  ⟨x.1.val, by
    change x.1.val < sourceDimension C.table.size
    simpa only [search_dimension program C] using x.1.isLt⟩

def identityRank : C.ranked.Rank ≃ Fin (Fintype.card C.ranked.Rank) where
  toFun z := ⟨z.val, by simpa only [Fintype.card_fin] using z.isLt⟩
  invFun z := ⟨z.val, by simpa only [Fintype.card_fin] using z.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def frame (x : SearchBasis C.ranked.Rank) :
    Frame (BinWordPredicate.width program C table) 2 1 (Fin 4 × Unit) :=
  (BinWordPredicate.inputs program C table (literalRank program C x), (0, (x.2, ())))

theorem inputs_injective : Function.Injective (BinWordPredicate.inputs program C table) := by
  intro x y h
  have hr := congrFun h BinWordDecoder.rankRegister
  change BitVec.ofNat (BinWordPredicate.width program C table) x.val =
    BitVec.ofNat (BinWordPredicate.width program C table) y.val at hr
  have hn := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (BinWordPredicate.rank_fits program C table x),
    Nat.mod_eq_of_lt (BinWordPredicate.rank_fits program C table y)] at hn
  exact Fin.ext hn

theorem frame_injective : Function.Injective (frame program C table) := by
  intro x y h
  have hv := inputs_injective program C table (congrArg Prod.fst h)
  have ht : x.2 = y.2 := congrArg (fun z => z.2.2.1) h
  have hn := congrArg (fun z : C.ranked.Rank => z.val) hv
  change x.1.val = y.1.val at hn
  exact Prod.ext (Fin.ext hn) ht

def selected : Fin (BinWordPredicate.code program C table captured).out ×
    Fin (BinWordPredicate.width program C table) :=
  ((BinWordPredicate.code program C table captured).result, ⟨0, NeZero.pos _⟩)

theorem marker_eq (x : SearchBasis C.ranked.Rank) :
    (marker (BinWordPredicate.code program C table captured).code
      (selected program C table captured) (frame program C table) x &&
        decide ((frame program C table x).2.2.1 = 0)) =
    markWith (identityRank program C) (BinWordPredicate.predicate program C table captured) x := by
  have hv : x.1.val < Fintype.card C.ranked.Rank := by
    simpa only [Fintype.card_fin, literalRank] using (literalRank program C x).isLt
  unfold markWith
  rw [dif_pos hv]
  have hd : (identityRank program C).symm ⟨x.1.val, hv⟩ = literalRank program C x := rfl
  rw [hd]
  rfl

noncomputable def phase : State (SearchBasis C.ranked.Rank) → State (SearchBasis C.ranked.Rank) :=
  logicalTaggedPhase (BinWordPredicate.code program C table captured).code
    (selected program C table captured) (frame program C table)

theorem phase_correct (v : State (SearchBasis C.ranked.Rank)) :
    phase program C table captured v =
      phaseFlip (markWith (identityRank program C)
        (BinWordPredicate.predicate program C table captured)) v :=
  TableWordSearch.tagged_program_phase_correct
    (BinWordPredicate.code program C table captured).code (selected program C table captured)
    (frame program C table) (frame_injective program C table) (fun _ => rfl)
    (identityRank program C) (BinWordPredicate.predicate program C table captured)
    (marker_eq program C table captured) v

/-- The global clean embedding has exact phase action, including outside-image
zero amplitudes. This is stronger than equality of probabilities alone. -/
theorem phase_executes (v : State (SearchBasis C.ranked.Rank)) :
    taggedPhase (BinWordPredicate.code program C table captured).code
      (selected program C table captured)
      (QuantumCleanCircuit.embedState
        (source (BinWordPredicate.code program C table captured).code (frame program C table)) v) =
    QuantumCleanCircuit.embedState
      (source (BinWordPredicate.code program C table captured).code (frame program C table))
      (phaseFlip (markWith (identityRank program C)
        (BinWordPredicate.predicate program C table captured)) v) := by
  rw [taggedPhase_executes _ _ _ (frame_injective program C table) (fun _ => rfl),
    funext (marker_eq program C table captured)]

noncomputable def law (iterations : ℕ) :=
  TableWordSearch.searchLaw (phase program C table captured) (identityRank program C)
    (BinWordPredicate.predicate program C table captured) (phase_correct program C table captured) iterations

theorem law_eq (iterations : ℕ) : law program C table captured iterations =
    SearchTrace.searchLawAt
      (fun z => (DenseAlgorithmBin.recoverPrepared
        (C.ranked.rankKey (FixedPredicateExecution.signedKey program)) C.ranked.validRanks table z).isSome)
      iterations := by
  rw [law, TableWordSearch.searchLaw_eq]
  exact BinWordPredicate.searchLaw_eq program C table captured iterations

end PESS.BinHybridSearch
