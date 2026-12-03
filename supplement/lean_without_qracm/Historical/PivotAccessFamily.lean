import Historical.PivotAccessExact
import Historical.BirthdayRetention

/-! One precomputed fixed-label dictionary, its ordinary finite addresses,
and recovery at a measured integer target. -/
namespace PESS.PivotAccess
open CorrectionAccess CorrectionRank DictionaryWords DictionaryCoverage PaperBirthday
open CountingAutomaton CountingEncoding PESSProof.Integer PESSProof.Dictionary

def pivotCap (h d w : ℕ) := 8*w*2^h / h.choose d
def correctionCap (d o w : ℕ) := 8*w*(2^d*2^o)

structure Family (p m : ℕ) where
  slots : Array (Fin p × ExactIndex)
  correction : ℤ → PreparedBin m

/-- The two eager arrays of suffix rows are built once. Each selected pivot
class is rejected or enumerated before its ordinary integer-key tree is built.
The resulting deposit is independent of any future query target. -/
def build (ws os : List ℕ) (p d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) : Family p (modulus ws p) :=
  let mkPivotBin := pivotBins ws p
  let cap := pivotCap ws.length d w
  let slots := Array.ofFn (fun i => (tape i,index ws (enumerate (mkPivotBin (tape i)) cap)))
  let ds := digits ws os p
  let suffix := (rows ds).1
  ⟨slots,fun s => select ds suffix ((target ws d s : ℤ) : ZMod (modulus ws p))⟩

def early {p m : ℕ} (F : Family p m) : Option MaskPair :=
  F.slots.toList.findSome? (fun row => row.2.early)

def read {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ) (cap : ℕ)
    (s : ℤ) (labelIndex rank : ℕ) : Option MaskPair :=
  F.slots[labelIndex]?.bind (fun row => query ws os row.2 (F.correction (s-row.1.val)) cap rank s)

theorem read_sound {p m : ℕ} [NeZero m] (F : Family p m) (ws os : List ℕ) (cap : ℕ)
    (s : ℤ) (idx rank : ℕ) {z : MaskPair} (h : read F ws os cap s idx rank = some z) :
    z.1.length=ws.length ∧ z.2.length=os.length ∧ fullValue ws os z.1 z.2=s := by
  obtain ⟨_,_,hr⟩ := Option.bind_eq_some_iff.mp h
  exact query_sound ws os _ _ cap rank s hr

theorem read_slot (ws os : List ℕ) (p d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) (i : Fin t) (cap rank : ℕ) (s : ℤ) :
    read (build ws os p d w tape) ws os cap s i.val rank =
      query ws os (index ws (enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w)))
        (bin ws os p d (s-(tape i).val)) cap rank s := by
  simp [read,build,i.isLt,bin]

theorem early_slot {ws os : List ℕ} {p d w t : ℕ} [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (tape : Fin t → Fin p) (i : Fin t) (h : (early (build ws os p d w tape)) = none) :
    (index ws (enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w))).early = none := by
  apply List.findSome?_eq_none_iff.mp h (tape i,index ws (enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w)))
  change (tape i,_) ∈ (Array.ofFn _).toList
  rw [Array.toList_ofFn]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem early_valid {ws os : List ℕ} {p d w t : ℕ} [NeZero (modulus ws p)] [NeZero (modulus [] p)]
    (tape : Fin t → Fin p) (hp : 0<p) {ab : MaskPair} (h : early (build ws os p d w tape) = some ab) :
    ab.1.length=ws.length ∧ ab.2.length=ws.length ∧ ab.1≠ab.2 ∧ pivotKey ws ab.1=pivotKey ws ab.2 := by
  obtain ⟨row,hr,hh⟩ := List.exists_of_findSome?_eq_some h
  change row ∈ (Array.ofFn _).toList at hr
  rw [Array.toList_ofFn] at hr
  obtain ⟨i,he⟩ := List.mem_ofFn.mp hr
  subst row
  have hs := early_sound ws _ hh
  have on (z : Mask) (hz : z ∈ enumerate (pivotBins ws p (tape i)) (pivotCap ws.length d w)) :
      z.length = ws.length :=
    ((enumerate_iff ws p hp (tape i) _ z).mp hz).2.1
  exact ⟨on _ hs.1,on _ hs.2.1,hs.2.2⟩

abbrev SmallAddress (t d o w : ℕ) := Fin t × Fin (correctionCap d o w)

theorem address_count (t d o w : ℕ) : Fintype.card (SmallAddress t d o w) = t * (8*w*(2^d*2^o)) := by
  exact (Fintype.card_congr (finProdFinEquiv :
    SmallAddress t d o w ≃ Fin (t*(correctionCap d o w)))).trans (Fintype.card_fin _)

/-- Every tape containing an acceptable label provides a working finite
address at the word's own target, unless a valid collision is already stored. -/
theorem recover_on_tape (ws os : List ℕ) (x y : Mask) (p d w : ℕ)
    [NeZero (modulus ws p)] [NeZero (modulus [] p)] {t : ℕ} (tape : Fin t → Fin p)
    (hx : x.length=ws.length) (hy : y.length=os.length) (hp : 0<p) (hd : d≤ws.length)
    (hR : 0 < x.length.choose d) (accept : ∃ i, tape i ∈ acceptable ws x d
      (domain ws.length d os.length) (cost ws os) (fullValue ws os x y) p hp w (2^d*2^os.length)) :
    let F := build ws os p d w tape
    (∃ z, early F=some z ∧ z.1.length=ws.length ∧ z.2.length=ws.length ∧
      z.1≠z.2 ∧ pivotKey ws z.1=pivotKey ws z.2) ∨
    (∃ a : SmallAddress t d os.length w, read F ws os (correctionCap d os.length w)
      (fullValue ws os x y) a.1.val a.2.val=some (x,y)) := by
  dsimp only
  cases he : early (build ws os p d w tape) with
  | some z => exact Or.inl ⟨z,rfl,early_valid tape hp he⟩
  | none =>
    obtain ⟨i,hi⟩ := accept
    have hlocal := accepted_exact ws os x y d p w hx hy hp hd hR (tape i) hi
    have hn := early_slot tape i he
    dsimp only at hlocal
    rcases hlocal with ⟨_,ha,_⟩ | ⟨_,j,hj,hit⟩
    · have contra : (none : Option MaskPair) = some _ := hn.symm.trans ha
      cases contra
    · refine Or.inr ⟨(i,⟨j,hj⟩),?_⟩
      rw [read_slot]
      exact hit

/-- Both the construction and the read are evaluated under the real prime
and conditional label-tape law. The probability applies to each fixed full input. -/
theorem probabilistic_recovery (ws os : List ℕ) (x y : Mask) (d w : ℕ)
    (hx : x.length=ws.length) (hy : y.length=os.length) (ok : balancedTest ws d=none) (hd : d≤ws.length)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*x.length.choose d) (hR : 0<x.length.choose d)
    (mult : 1000*(P.card+x.length.choose d*ws.sum.size) ≤ w*P.card) :
    (999:ℝ)/1001 ≤ (firstPrimeLaw P pr (4000*w)).mass (fun z =>
      let p := z.1.val
      letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (pr _ z.1.property).ne_zero⟩
      letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (pr _ z.1.property).ne_zero⟩
      let F := build ws os p d w z.2
      (∃ ab, early F=some ab ∧ ab.1.length=ws.length ∧ ab.2.length=ws.length ∧
        ab.1≠ab.2 ∧ pivotKey ws ab.1=pivotKey ws ab.2) ∨
      (∃ a : SmallAddress (4000*w) d os.length w, read F ws os (correctionCap d os.length w)
        (fullValue ws os x y) a.1.val a.2.val=some (x,y))) := by
  apply (first_retention_law ws os x y d w hx ok P pr short hR mult).trans
  apply DenseAlgorithmSampling.mass_mono
  intro z hz
  let p := z.1.val
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) (pr _ z.1.property).ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) (pr _ z.1.property).ne_zero⟩
  exact recover_on_tape ws os x y p d w z.2 hx hy (pr _ z.1.property).pos hd hR hz

end PESS.PivotAccess
