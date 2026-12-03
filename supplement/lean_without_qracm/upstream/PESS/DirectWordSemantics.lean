module

public import PESS.DirectWordProgram

@[expose] public section

/-! Exact connection between the dense direct word program and compact pair recovery. -/

namespace PESS.DirectWordSemantics

open scoped BigOperators
open CarryCore CompactBoxSplit KernelStructure CountingBitAdditive CountingBitSplit DirectBitRank

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

variable (program : CountingBitAdditive.Program) (i : Dim program) (h k : ℕ)
variable (hh : h = 2 ^ k) (hk : k ≤ (digit program i).length)
variable (table : SortedDictionary.Prepared (LowDigits (radix program) i h))

def data : DirectWordProgram.Data table.data.size where
  rightSize := Fintype.card (Right (radix program) i h)
  size := Fintype.card (InputBox program × Right (radix program) i h)
  fullTerms := fullTerms program
  rightTerms := rightTerms program i h k
  rankItems := rankItems (radix program) i h
  keys := Vector.ofFn (fun j => (fixedSplit program i h k hh hk).leftKey table.data[j])
  boundary := Vector.ofFn (fun j => table.data[j].val i)
  leftRanks := Vector.ofFn (fun j => naturalRank (radix program) table.data[j].val)
  boundaryPlace := place (rightRadix (radix program) i h) i
  boundaryRadix := rightRadix (radix program) i h i
  lowSize := h
  digitSize := radix program i

theorem queryKey_pair (u : InputBox program × Right (radix program) i h) :
    DirectWordProgram.queryKey (data program i h k hh hk table) (pairRank program i h u).val =
      (fixedSplit program i h k hh hk).value u.1 - (fixedSplit program i h k hh hk).rightKey u.2 := by
  simp only [DirectWordProgram.queryKey, data, pairRank_fst, pairRank_snd, fullTerms_value,
    rightTerms_value program i h k hh hk]
  rfl

theorem keys_eq : (fun j : Fin table.data.size => (data program i h k hh hk table).keys[j]) =
    SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table := by
  funext j
  simp [data, SortedDictionary.tableKey]

theorem index_pair (u : InputBox program × Right (radix program) i h) :
    DirectWordProgram.index (data program i h k hh hk table) (pairRank program i h u).val =
      (FixedLookup.lookup (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)
        ((fixedSplit program i h k hh hk).value u.1 - (fixedSplit program i h k hh hk).rightKey u.2)).index := by
  rw [DirectWordProgram.index, queryKey_pair, keys_eq]

theorem rightDigit_pair (u : InputBox program × Right (radix program) i h) :
    DirectWordProgram.rightDigit (data program i h k hh hk table) (pairRank program i h u).val = u.2.val i := by
  simp only [DirectWordProgram.rightDigit, data, pairRank_snd]
  exact CompactRightRank.digit_rank (radix program) i h u.2 i

theorem rightValue_pair (u : InputBox program × Right (radix program) i h) :
    DirectWordProgram.rightRankValue (data program i h k hh hk table) (pairRank program i h u).val =
      CompactWordArithmetic.sumValue (rankItems (radix program) i h)
        (CompactRightRank.rank (radix program) i h u.2).val := by
  simp only [DirectWordProgram.rightRankValue, data, pairRank_snd]

theorem decoded_rank (l : LowDigits (radix program) i h) (r : Right (radix program) i h)
    (y : InputBox program) (hy : (fixedSplit program i h k hh hk).decode (l, r) = some y) :
    (fullRank program y).val = naturalRank (radix program) l.val +
      CompactWordArithmetic.sumValue (rankItems (radix program) i h)
        (CompactRightRank.rank (radix program) i h r).val := by
  rw [fullRank_natural]
  change (decode (radix program) i h (l, r)).map (MixedRadix.digitEquiv (radix program)) = some y at hy
  obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp hy
  cases he
  unfold decode at hz
  split_ifs at hz with hb
  · have hez := Option.some.inj hz
    cases hez
    change naturalRank (radix program) (combine i h l.val r.val) = _
    exact combine_rank (radix program) i h l r

theorem lookup_recovered_value
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (u : InputBox program × Right (radix program) i h) (j : Fin table.data.size)
    (hj : (FixedLookup.lookup (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table)
      ((fixedSplit program i h k hh hk).value u.1 - (fixedSplit program i h k hh hk).rightKey u.2)).index = some j)
    (y : InputBox program) (hy : (fixedSplit program i h k hh hk).decode (table.data[j], u.2) = some y) :
    (fixedSplit program i h k hh hk).value y = (fixedSplit program i h k hh hk).value u.1 := by
  have hkey := (FixedLookup.lookup_correct _ hmono _ j).mp hj
  have henc := (fixedSplit program i h k hh hk).encode_decode table.data[j] u.2 y hy
  rw [(fixedSplit program i h k hh hk).additive y, henc]
  change (fixedSplit program i h k hh hk).leftKey table.data[j] + _ = _
  change (fixedSplit program i h k hh hk).leftKey table.data[j] = _ at hkey
  rw [hkey, sub_add_cancel]

/-- The exact direct-pair predicate, including rejection at the partial digit and distinctness. -/
theorem predicate_pair
    (hmono : StrictMono (SortedDictionary.tableKey (fixedSplit program i h k hh hk).leftKey table))
    (u : InputBox program × Right (radix program) i h) (t : ℕ) :
    DirectWordProgram.predicate (data program i h k hh hk table) (pairRank program i h u).val t =
      ((DenseAlgorithmDirect.capturedRecoverPair (fixedSplit program i h k hh hk) id table u).isSome &&
        decide (t = 0)) := by
  rw [DirectWordProgram.predicate, index_pair, rightDigit_pair, rightValue_pair]
  simp only [data, (pairRank program i h u).isLt, decide_true, Bool.true_and, pairRank_fst,
    Fin.getElem_fin, Vector.getElem_ofFn]
  let D := fixedSplit program i h k hh hk
  let found := (FixedLookup.lookup (SortedDictionary.tableKey D.leftKey table)
    (D.value u.1 - D.rightKey u.2)).index
  have hquery : (QuantumCompactAccess.query D id table (D.value u.1) u.2).value =
      (found.map (fun j => table.data[j])).bind (fun l => D.decode (l, u.2)) := rfl
  change (decide (t = 0) && (found.map _).getD false) = _
  unfold DenseAlgorithmDirect.capturedRecoverPair
  rw [hquery]
  cases hf : found with
  | none => simp
  | some j =>
      simp only [Option.map_some, Option.getD_some, Option.bind_some]
      simp only [Fin.getElem_fin]
      cases hy : D.decode (table.data[j], u.2) with
      | none =>
          have hb : ¬ table.data[j].val i + h * u.2.val i < radix program i := by
            change (decode (radix program) i h (table.data[j], u.2)).map
              (MixedRadix.digitEquiv (radix program)) = none at hy
            unfold decode at hy
            split_ifs at hy with hb
            · contradiction
            · exact hb
          simp only [Fin.getElem_fin] at hb
          simp [hb]
      | some y =>
          have hb : table.data[j].val i + h * u.2.val i < radix program i := by
            change (decode (radix program) i h (table.data[j], u.2)).map
              (MixedRadix.digitEquiv (radix program)) = some y at hy
            unfold decode at hy
            split_ifs at hy with hb
            · exact hb
            · contradiction
          have hval := lookup_recovered_value program i h k hh hk table hmono u j hf y hy
          have hyr := decoded_rank program i h k hh hk table.data[j] u.2 y hy
          have heq : (fullRank program u.1).val = naturalRank (radix program) table.data[j].val +
              CompactWordArithmetic.sumValue (rankItems (radix program) i h)
                (CompactRightRank.rank (radix program) i h u.2).val ↔ u.1 = y := by
            rw [← hyr]
            constructor
            · intro hr
              exact (fullRank program).injective (Fin.ext hr)
            · rintro rfl
              rfl
          simp only [Fin.getElem_fin] at hb heq hyr
          by_cases he : u.1 = y <;>
            simp [hb, heq, hyr, DenseAlgorithmDirect.key, hval, Bool.and_comm, he]

end PESS.DirectWordSemantics
