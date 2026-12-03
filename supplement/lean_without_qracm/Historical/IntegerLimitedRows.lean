import Historical.IntegerLimitedTargets
import Historical.ConcreteDictionary

/-! Identify the stored pivot and the unique signed-correction rank for
every successful lookup of the concrete two-prime dictionary. -/
namespace PESS.IntegerLimitedRows

open PESSProof.Dictionary PESSProof.Integer PaperBirthday PivotAccess
  PaperPivotLabels DictionaryWords CorrectionRank CorrectionAccess CountingEncoding
  ResidueFamily

theorem restore_spec (u : Mask) (s : List Sign) (x : Mask) (hit : restore u s=some x) :
    x.length=u.length ∧ dist u x=support s ∧ s=difference x u := by
  induction u generalizing s x with
  | nil =>
    cases s with
    | nil => simp [restore] at hit; subst x; decide
    | cons a s => simp [restore] at hit
  | cons b u ih =>
    cases s with
    | nil => simp [restore] at hit
    | cons a s =>
      cases b <;> cases a <;> simp only [restore] at hit <;> try contradiction
      all_goals
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨len,weight,code⟩ := ih s y hy
        simp_all [PESSProof.Dictionary.dist,xorWord,ones,support,difference]

private theorem table_member (key : Mask → ℤ) (xs : List Mask) (v : ℤ) (u : Mask)
    (lookup : (representativeTable key xs)[v]?=some u) : u∈xs := by
  induction xs with
  | nil => simp [representativeTable] at lookup
  | cons x xs ih =>
    rw [representativeTable,Std.TreeMap.getElem?_insert] at lookup
    by_cases hv : key x=v
    · simp [hv] at lookup
      simp [lookup]
    · have cmp : compare (key x) v ≠ .eq := by simpa using hv
      exact List.mem_cons_of_mem _ (ih (by simpa [cmp] using lookup))

private theorem lookup_member (ws : List ℕ) (xs : List Mask) (tree : ResidueBuckets.Bins)
    (r T k : ℕ) (v : ℤ) (u : Mask) (hit : ResidueBuckets.lookup (index ws xs) tree r T k v=some u) :
    u∈xs := by
  unfold ResidueBuckets.lookup at hit
  simp only at hit
  split at hit
  · contradiction
  · obtain ⟨j,_,hj⟩ := Option.bind_eq_some_iff.mp hit
    exact table_member (pivotKey ws) xs j u hj

variable {ws os : List ℕ} (C : Parameters ws os)

def row (z : C.First) (i : Fin C.labels) : List Mask :=
  let _ := C.emptyNe z
  enumerate (pivotBins ws z.1.val (z.2 i)) (pivotCap ws.length C.d C.w)

def correctBin (z : C.First) (i : Fin C.labels) (v : Fin C.cap) :=
  let _ := C.modulusNe z
  bin ws os z.1.val C.d ((v.val:ℤ)-(z.2 i).val)

theorem row_count (z : C.First) (i : Fin C.labels) :
    (row C z i).length ≤ pivotCap ws.length C.d C.w := by
  let _ := C.emptyNe z
  exact enumeration_cap ..

theorem row_length (z : C.First) (i : Fin C.labels) (u : Mask) (hu : u∈row C z i) :
    u.length=ws.length := by
  let _ := C.emptyNe z
  exact ((enumerate_iff ws _ (C.primeP _ z.1.property).pos _ _ _).mp hu).2.1

/-- The fixed output, its stored pivot, the table, the slot and target
determine this correction rank even if secondary slots are repeated. -/
theorem read_witness (z : C.Settings) (i : Fin C.labels) (j : Fin C.corrections)
    (k : Fin C.T) (v : Fin C.cap) (x : MaskPair)
    (hit : C.decode z v (C.coordinates ((i,j),k))=some x) :
    let _ := C.modulusNe z.1
    let B := correctBin C z.1 i v
    ∃ u ∈ row C z.1 i, x.1 ∈ sphere u C.d ∧ x.2 ∈ masks os.length ∧ j.val<B.size ∧
      ∀ t, t<B.size → (decodePrepared B t=some (encoded (difference x.1 u) x.2) ↔ t=j.val) := by
  rcases z with ⟨z,r⟩
  let _ := C.modulusNe z
  let _ := C.emptyNe z
  let b := correctBin C z i v
  rw [C.decode_slot z r i j k v] at hit
  unfold ResidueQuery.read at hit
  obtain ⟨out,run,valid⟩ := Option.bind_eq_some_iff.mp hit
  unfold ResidueQuery.validate at valid
  split at valid
  next validCondition =>
    obtain rfl := Option.some.inj valid
    split at run
    next good =>
      obtain ⟨ds,hds,query⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨pivot,hpivot,rest⟩ := Option.bind_eq_some_iff.mp query
      obtain ⟨x,hrest,answer⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj answer
      obtain ⟨c,hc,hcong,hcdec⟩ := total_decode ws os z.1.val C.d C.distance
        ((v.val:ℤ)-(z.2 i).val) ⟨j.val,good.2⟩
      have enc : ds = encoded c.1 c.2 := Option.some.inj (hds.symm.trans hcdec)
      obtain ⟨cs,cx⟩ := Finset.mem_product.mp hc
      obtain ⟨cslen,supportEq⟩ := (mem_patterns ..).mp (List.mem_toFinset.mp cs)
      have unpacked : unpack ws.length ds=c := by rw [enc,unpack_encoded _ _ cslen]
      rw [unpacked] at hrest
      have phit := lookup_member ws _ _ _ _ _ _ _ hpivot
      have rs := restore_spec pivot c.1 x hrest
      have unique := (member_rank ws os z.1.val C.d C.distance ((v.val:ℤ)-(z.2 i).val) c hc).mp hcong
      simp only [unpacked]
      refine ⟨pivot,phit,?_,List.mem_toFinset.mp cx,good.2,?_⟩
      · simp [sphere,rs.1,rs.2.1,supportEq,mem_masks_iff]
      · intro t lt
        rw [←rs.2.2]
        constructor
        · intro hitT
          exact unique.unique ⟨lt,hitT⟩ ⟨good.2,hcdec⟩
        · rintro rfl
          exact hcdec
    · contradiction
  · contradiction

end PESS.IntegerLimitedRows
