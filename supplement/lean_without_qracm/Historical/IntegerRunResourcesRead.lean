import Historical.IntegerRunResourcesBudget

/-! A costed fixed-table decoder. Counting the bit traversal alone omits the
numerical parse after unranking. The parser below consumes each coordinate's
places and selected word together and computes its binary value in one pass. -/
namespace PESS.IntegerRunResources
open CountingDigits CountingEncoding CountingAutomaton CorrectionRank CorrectionAccess
open IntegerHeadlinePrimary PivotAccess DictionaryWords
open scoped BigOperators

/-- Result, remaining stream, positional weight, and consumed-word work. -/
def consume {α : Type} : List α → List Bool → (ℕ × List Bool × ℕ) × ℕ
  | _::ds,b::bs =>
    let rest := consume ds bs
    ((rest.1.1 + (if b then rest.1.2.2 else 0), rest.1.2.1,2*rest.1.2.2),rest.2+5)
  | _,bs => ((0,bs,1),1)

theorem consume_value {α : Type} (ds : List α) (xs : List Bool) :
    (consume ds xs).1 =
      (CountingDigits.value (xs.take ds.length), xs.drop ds.length,2^(xs.take ds.length).length) := by
  induction ds generalizing xs with
  | nil => simp [consume,CountingDigits.value]
  | cons a ds ih =>
    cases xs with
    | nil => simp [consume,CountingDigits.value]
    | cons b bs =>
      simp [consume,ih,CountingDigits.value,pow_succ,Nat.add_comm,Nat.mul_comm]

theorem consume_work {α : Type} (ds : List α) (xs : List Bool) :
    (consume ds xs).2 ≤ 5*ds.length+1 := by
  induction ds generalizing xs with
  | nil => cases xs <;> rfl
  | cons a ds ih =>
    cases xs with
    | nil => simp [consume]
    | cons b bs => have := ih bs; simp only [consume,List.length_cons,Nat.mul_succ]; omega

def parseWords {m : ℕ} : List (List (Place m)) → List Bool → List ℕ × ℕ
  | [],_ => ([],1)
  | d::ds,bits =>
    let part := consume d bits
    let rest := parseWords ds part.1.2.1
    (part.1.1::rest.1,part.2+rest.2+1)

theorem parse_value {m : ℕ} (ds : List (List (Place m))) (bits : List Bool) :
    (parseWords ds bits).1 = (parseBits ds bits).map CountingDigits.value := by
  induction ds generalizing bits with
  | nil => rfl
  | cons d ds ih => simp only [parseWords,consume_value,ih,parseBits,List.map_cons]

theorem parse_work {m : ℕ} (ds : List (List (Place m))) (bits : List Bool) :
    (parseWords ds bits).2 ≤ 5*bitLength ds+2*ds.length+1 := by
  induction ds generalizing bits with
  | nil => simp [parseWords,bitLength]
  | cons d ds ih =>
    have a := consume_work d bits
    have b := ih (consume d bits).1.2.1
    simp only [parseWords,bitLength,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem parse_length {m : ℕ} (ds : List (List (Place m))) (bits : List Bool) :
    (parseWords ds bits).1.length = ds.length := by
  induction ds generalizing bits with
  | nil => rfl
  | cons d ds ih => simp [parseWords,ih]

/-- The transition program is supplied alongside its bin by the table builder. -/
def decodeCost {m : ℕ} [NeZero m] (b : PreparedBin m)
    (steps : List (Step (2*m))) (j : ℕ) : Option (List ℕ) × ℕ :=
  let u := CountingCost.unrankWithCost terminal steps b.rows b.start j
  match u.1 with
  | none => (none,u.2+1)
  | some bits =>
    let v := parseWords b.digits bits
    (some v.1,u.2+v.2+1)

theorem decodeCost_value {m : ℕ} [NeZero m] (b : PreparedBin m) (j : ℕ) :
    (decodeCost b (boxSteps b.digits) j).1 = decodePrepared b j := by
  simp only [decodeCost,CountingCost.unrank_output,decodePrepared]
  cases unrankFrom terminal (boxSteps b.digits) b.rows b.start j <;> simp [parse_value]

theorem decodeCost_work {m : ℕ} [NeZero m] (b : PreparedBin m) (j : ℕ) :
    (decodeCost b (boxSteps b.digits) j).2 ≤ 12*bitLength b.digits + 2*b.digits.length+5 := by
  have h := CountingCost.unrank_work terminal (boxSteps b.digits) b.rows b.start j
  rw [boxSteps_length] at h
  simp only [decodeCost]
  split
  · dsimp only; omega
  · rename_i bits hbits
    have hp := parse_work b.digits bits
    dsimp only; omega

theorem decodeCost_length {m : ℕ} [NeZero m] (b : PreparedBin m) (j : ℕ)
    (xs : List ℕ) (ok : (decodeCost b (boxSteps b.digits) j).1=some xs) :
    xs.length=b.digits.length := by
  simp only [decodeCost] at ok
  split at ok
  · contradiction
  · cases ok; exact parse_length ..

end PESS.IntegerRunResources
