module

public import PESS.BinHybridBackend

@[expose] public section

/-! The final measured decoder is paid by the actual retained execution
ledger, including internal dictionary collisions and enumeration. -/

namespace PESS.BinMeasuredResources

open CountingBitAdditive CountingBox SortedDictionary HybridExecution
open BinMeasuredDecode BinHybridBackend HybridBinExecution FixedPredicateExecution

variable {p : ℕ} [NeZero p] (program : Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

/-- Every nonempty list reserves one complete output decode in addition to
its actually executed sorting/key-comparison operations. -/
theorem preparation_and_decode (xs : List C.ranked.Rank) (hx : 0 < xs.length)
    (o : Option (C.ranked.Rank × C.ranked.Rank)) :
    (prepareWithCost (backend program C) xs).2 + (outputWithCost program C o).2 ≤
      (preparationUse (backend program C) xs).classicalOps := by
  have hd := output_work program C o
  have hm := Nat.le_mul_of_pos_right (50*descriptionSize program^2) hx
  change _ ≤ (prepareWithCost (backend program C) xs).2 + 50*descriptionSize program^2*xs.length
  omega

theorem early_collision_nonempty (xs : List C.ranked.Rank) (pair : C.ranked.Rank × C.ranked.Rank)
    (hc : (macroPrepare (backend program C) xs).1.collision = some pair) : 0 < xs.length := by
  cases xs with
  | nil =>
      simp [macroPrepare, SortCost.sortWithCost, DenseAlgorithmDictionaryCost.prepareWithCost,
        DenseAlgorithmDictionaryCost.adjacentWithCost] at hc
  | cons x xs => simp

/-- An enumeration or a preparation-stage collision pays its exact final
decoder. Empty enumeration returns failure and performs zero decode work. -/
theorem collision_reserved (xs : List C.ranked.Rank) :
    (prepareWithCost (backend program C) xs).2 +
      (outputWithCost program C (macroPrepare (backend program C) xs).1.collision).2 ≤
      (preparationUse (backend program C) xs).classicalOps := by
  cases xs with
  | nil =>
      simp [macroPrepare, SortCost.sortWithCost, DenseAlgorithmDictionaryCost.prepareWithCost,
        DenseAlgorithmDictionaryCost.adjacentWithCost, outputWithCost, preparationUse]
  | cons x xs => exact preparation_and_decode program C _ (by simp) _

/-- Query recovery and the subsequent pair decode fit together inside the
single classical envelope in `queryUse`; they are not each charged against
the whole envelope independently. This covers the empty sampled-list path
as well as all nonempty query paths. -/
theorem query_recovery_and_decode (table : Prepared C.ranked.Rank) (z : C.ranked.Rank)
    (o : Option (C.ranked.Rank × C.ranked.Rank)) (j : ℕ) :
    (recoverWithCost program C table (capture program C table) z).2 +
      (outputWithCost program C o).2 ≤ (queryUse program C table j).classicalOps := by
  have hr := recover_work program C table (capture program C table) z
  have hd := output_work program C o
  change _ ≤ 100*descriptionSize program^2+8*(table.data.size.log2+1)+6
  omega

end PESS.BinMeasuredResources
