module

public import PESS.FixedPredicateExecution
public import PESS.ClassicalDescriptionTransport

@[expose] public section

/-! Actual typed postmeasurement decoding of a sampled bin rank.  The
counted unranker supplies the coordinate list, followed by an explicit
materialized coordinate copy.  The result is the exact partial decoder
used by the finite success law. -/

namespace PESS.BinMeasuredDecode

open CountingBitAdditive CountingBox CountingEncoding DenseAlgorithmRanked
open FixedPredicateExecution ClassicalCoordinates

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {p : ℕ} [NeZero p] (program : Program) {r : ZMod p}
variable (C : Certified (reduced p program) r)

def boxWithCost (i : Fin C.table.size) : Box (bounds (reduced p program)) × ℕ :=
  let decoded := decodeWithCost C.table i.val
  let xs := decoded.1.getD []
  have hxs : xs = C.decodedList i := by
    simp only [xs, decoded, decode_output, C.decodedList_eq, Option.getD_some]
  let box := fromValid (bounds (reduced p program)) xs (by
    rw [hxs]
    exact (valid_iff _ _).mp (C.decodedList_spec i).1)
  let copied := ClassicalDescriptionTransport.copyBox _ box
  (copied.value, decoded.2 + copied.cost)

theorem box_value (i : Fin C.table.size) : (boxWithCost program C i).1 = C.decodedBox i := by
  apply toList_injective
  simp only [boxWithCost, ClassicalDescriptionTransport.copyBox_value,
    toList_fromValid, decode_output, C.decodedList_eq, Option.getD_some,
    C.decodedBox_toList]

theorem box_work (i : Fin C.table.size) :
    (boxWithCost program C i).2 ≤ 22*descriptionSize program^2 := by
  have hd := decode_work C.table i.val
  have hbits : bitLength C.table.digits = CountingResource.programBits program := by
    rw [C.table_eq]
    exact CountingRankerCost.reduced_bitLength program
  have hlen : C.table.digits.length = program.length := by
    rw [C.table_eq]
    simp [prepareBin, reduced]
  rw [hbits, hlen] at hd
  simp only [boxWithCost, ClassicalDescriptionTransport.copyBox_cost, bounds,
    List.length_map, reduced]
  unfold descriptionSize
  nlinarith only [hd, Nat.zero_le (CountingResource.programBits program), Nat.zero_le program.length]

def rankWithCost (z : C.ranked.Rank) : Option (Box (bounds (reduced p program))) × ℕ :=
  if hz : z.val < C.table.size then
    let result := boxWithCost program C ⟨z.val,hz⟩
    (some result.1, result.2+1)
  else (none,1)

theorem rank_value (z : C.ranked.Rank) :
    (rankWithCost program C z).1 = C.ranked.decodePadded z := by
  by_cases hz : z.val < C.table.size
  · simp only [rankWithCost, Ranked.decodePadded, Certified.ranked, hz, ↓reduceDIte, box_value]
  · simp only [rankWithCost, Ranked.decodePadded, Certified.ranked, hz, ↓reduceDIte]

theorem rank_work (z : C.ranked.Rank) :
    (rankWithCost program C z).2 ≤ 23*descriptionSize program^2 := by
  have hpos : 1 ≤ descriptionSize program := by unfold descriptionSize; omega
  have hs := Nat.one_le_pow 2 _ hpos
  unfold rankWithCost
  split_ifs with hz
  · have hb := box_work program C ⟨z.val,hz⟩
    dsimp only
    omega
  · dsimp only
    omega

def pairWithCost (pair : C.ranked.Rank × C.ranked.Rank) :
    Option (Box (bounds (reduced p program)) × Box (bounds (reduced p program))) × ℕ :=
  let left := rankWithCost program C pair.1
  match left.1 with
  | none => (none,left.2+1)
  | some x =>
      let right := rankWithCost program C pair.2
      (right.1.map (fun y => (x,y)),left.2+right.2+1)

theorem pair_value (pair : C.ranked.Rank × C.ranked.Rank) :
    (pairWithCost program C pair).1 = C.ranked.decodePair pair := by
  simp only [pairWithCost, Ranked.decodePair, ← rank_value]
  cases h : (rankWithCost program C pair.1).1 <;> rfl

theorem pair_work (pair : C.ranked.Rank × C.ranked.Rank) :
    (pairWithCost program C pair).2 ≤ 47*descriptionSize program^2 := by
  have hx := rank_work program C pair.1
  have hy := rank_work program C pair.2
  have hs := Nat.one_le_pow 2 _ (show 1 ≤ descriptionSize program by unfold descriptionSize; omega)
  dsimp only [pairWithCost]
  cases he : (rankWithCost program C pair.1).1 <;> dsimp only <;> omega

def outputWithCost (o : Option (C.ranked.Rank × C.ranked.Rank)) :
    Option (Box (bounds (reduced p program)) × Box (bounds (reduced p program))) × ℕ :=
  match o with
  | none => (none,0)
  | some pair =>
      let result := pairWithCost program C pair
      (result.1,result.2+1)

theorem output_value (o : Option (C.ranked.Rank × C.ranked.Rank)) :
    (outputWithCost program C o).1 = o.bind C.ranked.decodePair := by
  cases o <;> simp only [outputWithCost, Option.bind_none, Option.bind_some, pair_value]

theorem output_work (o : Option (C.ranked.Rank × C.ranked.Rank)) :
    (outputWithCost program C o).2 ≤ 50*descriptionSize program^2 := by
  cases o with
  | none => exact Nat.zero_le _
  | some pair =>
      have hp := pair_work program C pair
      have hs := Nat.one_le_pow 2 _ (show 1 ≤ descriptionSize program by unfold descriptionSize; omega)
      dsimp only [outputWithCost]
      omega

end PESS.BinMeasuredDecode
