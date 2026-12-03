import Historical.IntegerRunResources

/-! Prepared classical arrays for the measured-address decoders. Both dynamic
programs and all pivot rows are computed outside the query closure. -/
namespace PESS.IntegerRunResources

open PivotAccess IntegerHeadlinePrimary CorrectionRank CorrectionAccess DictionaryWords CountingEncoding ResidueFamily

structure Tables (p m : ℕ) where
  rows : Array (Fin p × Row)
  correction : ℤ → PreparedBin m

def build (ws os : List ℕ) (p r d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) : Tables p (modulus ws p) :=
  let pivot := pivotBins ws p
  let cap := pivotCap ws.length d w
  let out := Array.ofFn fun i => (tape i,(prepareRow ws r (enumerate (pivot (tape i)) cap)).1)
  let ds := digits ws os p
  let suffix := (CorrectionRank.rows ds).1
  ⟨out, fun s => select ds suffix ((target ws d s : ℤ) : ZMod (modulus ws p))⟩

def readRow {m : ℕ} [NeZero m] (ws os : List ℕ) (row : Row) (b : PreparedBin m)
    (cap rank r T k Q : ℕ) (v : ℤ) : Option MaskPair :=
  (if b.size ≤ cap ∧ rank < b.size then do
    let digits ← decodePrepared b rank
    let z := unpack ws.length digits
    let u ← (lookupBoth row.primary row.secondary r T k (v-cost ws os z)).1
    let x ← restore u z.1
    return (x,z.2)
  else none).bind (ResidueQuery.validate ws os Q v)

theorem readRow_eq {m : ℕ} [NeZero m] (ws os : List ℕ) (xs : List Mask)
    (b : PreparedBin m) (cap rank r T k Q : ℕ) (v : ℤ) (hr : 0<r) :
    readRow ws os (prepareRow ws r xs).1 b cap rank r T k Q v =
      ResidueQuery.read ws os (index ws xs) (ResidueBuckets.build r (index ws xs).entries.keys)
        b cap rank r T k Q v := by
  simp only [readRow,ResidueQuery.read,lookup_value ws r hr]

def early {p m : ℕ} (tab : Tables p m) :=
  tab.rows.toList.findSome? (fun row => row.2.early)

theorem early_eq (ws os : List ℕ) (p r d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    early (build ws os p r d w tape) = PivotAccess.early (PivotAccess.build ws os p d w tape) := by
  have across {α : Type} (f : Fin t → α) (g : α → Option MaskPair) :
      (List.ofFn f).findSome? g = (List.ofFn (id : Fin t → Fin t)).findSome? (g ∘ f) := by
    rw [← List.findSome?_map, List.map_ofFn]
    rfl
  simp only [early,build,PivotAccess.early,PivotAccess.build,Array.toList_ofFn]
  rw [across (g := fun row : Fin p × Row => row.2.early),
      across (g := fun row : Fin p × ExactIndex => row.2.early)]
  simp only [Function.comp_def, early_value]

def decode {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) :
    Fin C.cap → Fin C.addressSize → Option MaskPair :=
  letI := C.modulusNe z.1
  letI := C.emptyNe z.1
  let F := build ws os z.1.1.val z.2.val C.d C.w z.1.2
  fun target a =>
    let pos := C.coordinates.symm a
    F.rows[pos.1.1.val]?.bind fun row =>
      readRow ws os row.2 (F.correction ((target.val:ℤ)-row.1.val))
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (z.1.1.val*z.2.val) target.val

theorem decode_eq {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings) :
    decode C z = C.decode z := by
  funext v a
  obtain ⟨⟨⟨i,j⟩,k⟩, rfl⟩ := C.coordinates.surjective a
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  rw [C.decode_slot]
  simp [decode,build,bin,readRow_eq _ _ _ _ _ _ _ _ _ _ _ (C.primeR _ z.2.property).pos]

end PESS.IntegerRunResources
