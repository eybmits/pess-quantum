import Historical.ResidueQuery

/-! Prepare the secondary arrays once for each complete first-prime tape.
A query selects one tape slot, one signed correction, and one bounded slot
in a secondary array. All three coordinates are packed into one finite rank. -/
namespace PESS.ResidueFamily
open PivotAccess CorrectionAccess DictionaryWords PaperBirthday
open PESSProof.Dictionary

structure Parameters (ws os : List ℕ) where
  d : ℕ
  w : ℕ
  T : ℕ
  cap : ℕ
  P : Finset ℕ
  R : Finset ℕ
  nonemptyP : P.Nonempty
  nonemptyR : R.Nonempty
  primeP : ∀ p ∈ P,p.Prime
  primeR : ∀ r ∈ R,r.Prime
  wpos : 0<w
  Tpos : 0<T
  capPos : 0<cap
  upper : ∀ p ∈ P,∀ r∈R,p*r≤cap
  shortTest : balancedTest ws d=none
  distance : d≤ws.length
  choosePos : 0<ws.length.choose d
  short : ∀ p∈P,p≤2*ws.length.choose d
  mult : 1000*(P.card+ws.length.choose d*ws.sum.size) ≤ w*P.card
  second : 1000*pivotCap ws.length d w*ws.sum.size ≤ T*R.card

namespace Parameters
variable {ws os : List ℕ} (C : Parameters ws os)
instance : Nonempty C.P := Finset.nonempty_coe_sort.mpr C.nonemptyP
instance : Nonempty C.R := Finset.nonempty_coe_sort.mpr C.nonemptyR
instance : NeZero C.cap := ⟨C.capPos.ne'⟩
abbrev labels := 4000*C.w
abbrev corrections := correctionCap C.d os.length C.w
abbrev addressSize := (C.labels*C.corrections)*C.T
instance : NeZero C.addressSize := by
  have h := C.wpos
  have h' := C.Tpos
  refine ⟨(show 0 < (4000*C.w*(8*C.w*(2^C.d*2^os.length)))*C.T by positivity).ne'⟩

abbrev First := FirstDraw C.P C.labels
abbrev Settings := PrimeSettings C.P C.R C.labels
theorem modulusNe (z : C.First) : NeZero (modulus ws z.1.val) :=
  ⟨Nat.mul_ne_zero (by omega) (C.primeP _ z.1.property).ne_zero⟩
theorem emptyNe (z : C.First) : NeZero (modulus [] z.1.val) :=
  ⟨Nat.mul_ne_zero (by decide) (C.primeP _ z.1.property).ne_zero⟩

def firstTable (z : C.First) : Family z.1.val (modulus ws z.1.val) :=
  letI := C.modulusNe z
  letI := C.emptyNe z
  PivotAccess.build ws os z.1.val C.d C.w z.2

def earlyPair (z : C.Settings) : Option (MaskPair × MaskPair) :=
  (early (C.firstTable z.1)).map (liftEarly os)

def coordinates :
    ((Fin C.labels × Fin C.corrections) × Fin C.T) ≃ Fin C.addressSize :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def prepare {p m : ℕ} (F : Family p m) (r : ℕ) :
    Array (Fin p × ExactIndex × ResidueBuckets.Bins) :=
  F.slots.map fun row => (row.1,row.2,ResidueBuckets.build r row.2.entries.keys)

/-- After building both tables, the closure captures the ordinary secondary
arrays and the shared prepared correction rows. -/
def decode (z : C.Settings) : Fin C.cap → Fin C.addressSize → Option MaskPair :=
  letI := C.modulusNe z.1
  let F := C.firstTable z.1
  let rows := prepare F z.2.val
  fun target a =>
    let pos := C.coordinates.symm a
    rows[pos.1.1.val]?.bind fun row =>
      ResidueQuery.read ws os row.2.1 row.2.2 (F.correction ((target.val:ℤ)-row.1.val))
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (z.1.1.val*z.2.val) target.val

theorem decode_sound (z : C.Settings) (v : Fin C.cap) (a : Fin C.addressSize) {x : MaskPair}
    (hit : C.decode z v a=some x) : x.1.length=ws.length ∧ x.2.length=os.length := by
  let _ := C.modulusNe z.1
  obtain ⟨row,_,hr⟩ := Option.bind_eq_some_iff.mp hit
  have hh := ResidueQuery.sound ws os row.2.1 row.2.2 _ _ _ _ _ _ _ _ _ hr
  exact ⟨hh.1,hh.2.1⟩

theorem decode_slot (z : C.First) (r : C.R) (i : Fin C.labels) (j : Fin C.corrections)
    (k : Fin C.T) (v : Fin C.cap) :
    letI := C.modulusNe z
    letI := C.emptyNe z
    let p := z.1.val
    let idx := index ws (enumerate (pivotBins ws p (z.2 i)) (pivotCap ws.length C.d C.w))
    C.decode (z,r) v (C.coordinates ((i,j),k)) =
      ResidueQuery.read ws os idx (ResidueBuckets.build r.val idx.entries.keys)
      (bin ws os p C.d ((v.val:ℤ)-(z.2 i).val)) C.corrections j.val r.val C.T k.val (p*r.val) v.val := by
  simp [decode,prepare,firstTable,PivotAccess.build,bin]

theorem early_sound (z : C.Settings) {ab : MaskPair × MaskPair} (h : C.earlyPair z=some ab) :
    validPair ws os id ab := by
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp h
  have hu' := early_valid z.1.2 (C.primeP _ z.1.1.property).pos hu
  subst ab
  refine ⟨hu'.1,by simp [liftEarly],hu'.2.1,by simp [liftEarly],
    fun e => hu'.2.2.1 (congrArg Prod.fst e),?_⟩
  exact congrArg (fun a : ℤ => a+(PESSProof.Integer.selectedSum os (List.replicate os.length false):ℤ)) hu'.2.2.2

end Parameters
end PESS.ResidueFamily
