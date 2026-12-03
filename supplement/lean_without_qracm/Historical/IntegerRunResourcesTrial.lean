import Historical.IntegerRunResourcesLookup
import IntegerHeadline

/-! Per-history operation accounting for the dense table lookup, including
the bitwise parse, both ordinary tries and the validation of returned masks. -/
namespace PESS.IntegerRunResources
open PivotAccess IntegerHeadlinePrimary CorrectionRank CorrectionAccess DictionaryWords
open CountingEncoding CountingDigits CountingAutomaton ResidueFamily
open IntegerHeadlineBudget
open scoped BigOperators

theorem digit_lengths (ws os : List ℕ) (p : ℕ) :
    bitLength (digits ws os p) = 2*ws.length+os.length ∧
    (digits ws os p).length=ws.length+os.length := by
  constructor
  · unfold digits
    rw [CountingRankerCost.reduced_bitLength]
    simp [CountingResource.programBits,program,signedDigit,binaryDigit,List.map_map,Function.comp_def]
    omega
  · simp [digits,CountingBitAdditive.reduced,program]

/-- Construct and share the transition list as well as the two suffix tables;
each reached decoder uses the already materialized classical row. -/
def measured {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) :
    Fin C.cap → Fin C.addressSize → Option MaskPair × ℕ :=
  letI := C.modulusNe z.1
  letI := C.emptyNe z.1
  let p := z.1.1.val
  let steps := boxSteps (digits ws os p)
  let F := IntegerRunResources.build ws os p z.2.val C.d C.w z.1.2
  fun target a =>
    let pos := C.coordinates.symm a
    match F.rows[pos.1.1.val]? with
    | none => (none,8)
    | some row =>
      let hit := readWithCost ws os row.2 (F.correction ((target.val:ℤ)-row.1.val)) steps
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (p*z.2.val) target.val
      (hit.1, hit.2+8)

theorem measured_eq {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)
    (v : Fin C.cap) (a : Fin C.addressSize) : (measured C z v a).1=C.decode z v a := by
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  rw [←decode_eq]
  simp only [measured,decode,C.coordinates.symm_apply_apply,IntegerRunResources.build,
    Array.getElem?_ofFn]
  simp only [dite_eq_left i.isLt,Option.bind_some]
  apply read_value

def queryFactor (h o D r T : ℕ) := 12*(2*h+o)+5*(h+o)+7*h+3*o+r.size+T+D+46

theorem measured_work {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)
    (v : Fin C.cap) (a : Fin C.addressSize) :
    (measured C z v a).2 ≤ queryFactor ws.length os.length ws.sum.size z.2.val C.T := by
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  simp only [measured,C.coordinates.symm_apply_apply,IntegerRunResources.build,
    Array.getElem?_ofFn,dite_eq_left i.isLt]
  apply (Nat.add_le_add_right (read_work ..) 8).trans
  dsimp only [select,prepareRow,prepare,queryFactor]
  obtain ⟨hb,hl⟩ := digit_lengths ws os z.1.1.val
  rw [hb,hl]

def tapeCost {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) {K : ℕ}
    (v : Fin C.cap) (a b : Fin K → Fin C.addressSize) :=
  ∑ i, ((measured C z v (a i)).2+(measured C z v (b i)).2)

theorem tape_work {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) {K : ℕ}
    (v : Fin C.cap) (a b : Fin K → Fin C.addressSize) :
    tapeCost C z v a b ≤ K*(2*queryFactor ws.length os.length ws.sum.size z.2.val C.T) := by
  apply (Finset.sum_le_sum (g := fun _ : Fin K =>
      2*queryFactor ws.length os.length ws.sum.size z.2.val C.T) (s:=Finset.univ) ?_).trans_eq (by simp)
  intro i _
  have := measured_work C z v (a i)
  have := measured_work C z v (b i)
  omega

end PESS.IntegerRunResources
