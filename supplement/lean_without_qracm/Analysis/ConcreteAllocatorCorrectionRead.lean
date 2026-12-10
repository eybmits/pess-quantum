import Analysis.ConcreteAllocatorDPBuild
import Historical.IntegerRunResourcesLookup
import Historical.IntegerMeasuredRead

/-! Read through both the row-zero count and suffix transitions of the arena
in the ordinary correction-table lookup. The existing classical trie and
witness check consume the returned correction unchanged. -/
namespace PESS.ConcreteAllocatorCorrectionRead
open ConcreteAllocatorDPBuild ConcreteAllocator CountingEncoding CountingDigits CorrectionRank
open IntegerRunResources IntegerHeadlinePrimary PivotAccess

noncomputable section

variable {n m : ℕ} [NeZero m]
variable {state : ConcreteAllocator.State n} {ds : List (List (Place m))}

def readWith {A : Type} (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (cap rank : ℕ) (finish : List ℕ → Option A × ℕ) : Option A × ℕ :=
  let s := stateEquiv m (false,residue)
  let count := lookupBuilt built 0 s
  if count ≤ cap ∧ rank < count then
    let answer := queryBuilt built s rank
    (answer.1.bind (fun bits => (finish (parseWords ds bits).1).1),answer.2+1)
  else (none,1)

theorem readWith_value {A : Type} (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (cap rank : ℕ) (finish : List ℕ → Option A × ℕ) :
    let b := select ds (rows ds).1 residue
    (readWith built residue cap rank finish).1 =
      if b.size ≤ cap ∧ rank < b.size then (next (decodeCost b (boxSteps ds) rank) finish).1 else none := by
  let s := stateEquiv m (false,residue)
  let b := select ds (rows ds).1 residue
  have st : b.start = s := rfl
  have head : lookupBuilt built 0 s = b.size := by
    have hl : 0 < (boxSteps ds).length+1 := Nat.succ_pos _
    simp only [lookupBuilt,dite_eq_left hl]
    unfold b select rows
    rw [CountingCost.compile_output]
    exact built.agrees 0 s
  have answer : (queryBuilt built s rank).1 =
      (CountingCost.unrankWithCost terminal (boxSteps ds) b.rows b.start rank).1 := by
    rw [CountingCost.unrank_output, st]
    unfold b select rows
    rw [CountingCost.compile_output]
    exact (query_built built s rank).1
  change (readWith built residue cap rank finish).1 =
    if b.size ≤ cap ∧ rank < b.size then (next (decodeCost b (boxSteps ds) rank) finish).1 else none
  simp only [readWith]
  rw [head]
  split_ifs with valid
  · rw [next_value]
    simp only [decodeCost]
    rw [answer]
    cases (CountingCost.unrankWithCost terminal (boxSteps ds) b.rows b.start rank).1 <;> rfl
  · rfl

private theorem readWith_count {A : Type} (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (cap rank : ℕ) (finish : List ℕ → Option A × ℕ) :
    (readWith built residue cap rank finish).2 ≤ bitLength ds+1 := by
  simp only [readWith]
  split
  · have reads := (query_built built (stateEquiv m (false,residue)) rank).2
    rw [boxSteps_length] at reads
    exact Nat.add_le_add_right reads 1
  · omega

/-- The measured counter is checked before decoding, as in `readWithCost`.
The counter measures only reads from the ordinary arena. -/
def read (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (row : Row) (cap rank r T k Q : ℕ) (value : ℤ) : Option MaskPair × ℕ :=
  readWith built residue cap rank (readDigits ws os row r T k Q value)

/-- For every rank, including an out-of-range rank, the arena-backed lookup
returns the existing dense decoder's exact correction result. -/
theorem read_value (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (row : Row) (cap rank r T k Q : ℕ) (value : ℤ) :
    let b := select ds (rows ds).1 residue
    (read built residue ws os row cap rank r T k Q value).1 =
      (readWithCost ws os row b (boxSteps ds) cap rank r T k Q value).1 := by
  dsimp only [read]
  rw [readWith_value,readWithCost]
  split <;> rfl

/-- One head-count read and at most one suffix-row read for each encoded bit. -/
theorem read_count (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (row : Row) (cap rank r T k Q : ℕ) (value : ℤ) :
    (read built residue ws os row cap rank r T k Q value).2 ≤ bitLength ds+1 :=
  readWith_count ..

/-- The measured decoder shares the rank lookup and completes it with its
ordinary exact-integer trie search. -/
def readMeasured (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (primary : Prepared) (cap rank : ℕ) (value : ℤ) : Option MaskPair × ℕ :=
  readWith built residue cap rank (IntegerMeasuredRead.digits ws os primary value)

/-- The measured recovery's exact-trie query consumes the same correction
and returns the same result at each reached address. -/
theorem measured_value (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (primary : Prepared) (cap rank : ℕ) (value : ℤ) :
    let b := select ds (rows ds).1 residue
    (readMeasured built residue ws os primary cap rank value).1 =
      (IntegerMeasuredRead.queryCost ws os primary b (boxSteps ds) cap rank value).1 := by
  dsimp only [readMeasured]
  rw [readWith_value,IntegerMeasuredRead.queryCost]
  split <;> rfl

theorem measured_count (built : Built state terminal (boxSteps ds)) (residue : ZMod m)
    (ws os : List ℕ) (primary : Prepared) (cap rank : ℕ) (value : ℤ) :
    (readMeasured built residue ws os primary cap rank value).2 ≤ bitLength ds+1 :=
  readWith_count ..

end
end PESS.ConcreteAllocatorCorrectionRead
