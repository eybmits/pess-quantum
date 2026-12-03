import Historical.IntegerRunResourcesEnvelope
import Historical.IntegerHeadlineRecovery

/-! The small branch needs an exact integer pivot (a primary trie lookup)
after the residue is measured. The target and rank are classical. -/
namespace PESS.IntegerMeasuredRead
open IntegerRunResources IntegerHeadlinePrimary PivotAccess CorrectionRank CorrectionAccess
open DictionaryWords CountingEncoding CountingAutomaton CountingDigits

def exactHit (ws os : List ℕ) (table : Prepared) (v : ℤ) (z : Code) : Option Mask × ℕ :=
  let a := signedKey ws z.1
  let b := sumKey os z.2
  let out := lookup table (v-(a.1+b.1))
  (out.1,a.2+b.2+out.2+2)

private theorem exact_value (ws os : List ℕ) (pivots : List Mask) (v : ℤ) (z : Code) :
    (exactHit ws os (prepare ws pivots).1 v z).1 = (index ws pivots).entries[v-cost ws os z]? := by
  simp [exactHit,lookup_eq,signed_value,sumKey_value,cost]

def digits (ws os : List ℕ) (table : Prepared) (v : ℤ) (xs : List ℕ) :=
  let split := unpackCost ws.length xs
  let found := next (exactHit ws os table v split.1) (reconstruct split.1)
  let valid := next found (validateCost ws os 0 v)
  (valid.1,valid.2+split.2+1)

private theorem digits_work (ws os : List ℕ) (pivots : List Mask) (v : ℤ) (xs : List ℕ) :
    (digits ws os (prepare ws pivots).1 v xs).2 ≤
      7*ws.length+3*os.length+3*xs.length+ws.sum.size+36 := by
  let z := (unpackCost ws.length xs).1
  have hs : z.1.length ≤ ws.length := by simp [z,unpack_value,unpack]
  have ho : z.2.length ≤ xs.length := by simp [z,unpack_value,unpack]
  let search := exactHit ws os (prepare ws pivots).1 v z
  let found := next search (reconstruct z)
  have a : search.2 ≤ 2*ws.length+os.length+ws.sum.size+9 := by
    have := lookup_work ws pivots (v-((signedKey ws z.1).1+(sumKey os z.2).1))
    have := signed_work ws z.1
    have := sumKey_work os z.2
    dsimp only [search,exactHit]; omega
  have b := next_work search (reconstruct z) (2*ws.length+2) (by
    intro u _
    have := restore_work u z.1
    simp only [reconstruct]; omega)
  have c := next_work found (validateCost ws os 0 v) (3*ws.length+2*os.length+xs.length+10) (by
    intro xy h
    change (next search (reconstruct z)).1 = some xy at h
    rw [next_value] at h
    obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hu
    have := restore_length u z.1 x hx
    exact (validate_work ws os 0 v (x,z.2)).trans (by dsimp only; omega))
  have uu := unpack_work ws.length xs
  change (next found (validateCost ws os 0 v)).2+(unpackCost ws.length xs).2+1 ≤ _
  change found.2 ≤ _ at b
  omega

def queryCost {m : ℕ} [NeZero m] (ws os : List ℕ) (table : Prepared) (b : PreparedBin m)
    (steps : List (Step (2*m))) (cap rank : ℕ) (v : ℤ) : Option MaskPair × ℕ :=
  if b.size ≤ cap ∧ rank < b.size then
    let out := next (decodeCost b steps rank) (digits ws os table v)
    (out.1,out.2+2)
  else (none,2)

theorem query_value {m : ℕ} [NeZero m] (ws os : List ℕ) (pivots : List Mask)
    (b : PreparedBin m) (cap rank : ℕ) (v : ℤ) :
    (queryCost ws os (prepare ws pivots).1 b (boxSteps b.digits) cap rank v).1 =
      query ws os (index ws pivots) b cap rank v := by
  simp only [queryCost,query]
  split
  · simp [next_value, decodeCost_value,digits,unpack_value,exact_value,reconstruct,restore_value,
      validate_value,ResidueQuery.validate,checked,fullKey,Option.bind_assoc,Option.map_eq_bind]
  · rfl

theorem query_work {m : ℕ} [NeZero m] (ws os : List ℕ) (pivots : List Mask) (b : PreparedBin m)
    (cap rank : ℕ) (v : ℤ) :
    (queryCost ws os (prepare ws pivots).1 b (boxSteps b.digits) cap rank v).2 ≤
      12*bitLength b.digits+5*b.digits.length+7*ws.length+3*os.length+ws.sum.size+44 := by
  have a := decodeCost_work b rank
  have bnd := next_work (decodeCost b (boxSteps b.digits) rank) (digits ws os (prepare ws pivots).1 v)
    (7*ws.length+3*os.length+3*b.digits.length+ws.sum.size+36) (by
      intro xs hx
      simpa only [decodeCost_length b rank xs hx] using digits_work ws os pivots v xs)
  simp only [queryCost]
  split <;> dsimp only <;> omega

end PESS.IntegerMeasuredRead
