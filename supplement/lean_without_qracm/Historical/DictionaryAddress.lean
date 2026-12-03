import Historical.CorrectionAccess

/-! Conversion of a retained label into a rank of the actual correction
table, bounded by the same truncation test that selects the label. -/
namespace PESS.DictionaryAddress
open DictionaryWords CorrectionRank CorrectionAccess PaperPivotLabels DictionaryCoverage TruncatedLabels
open PESSProof.Dictionary PESSProof.Integer CountingEncoding

def fiber (ws os : List ℕ) (p d : ℕ) (r : ℤ) :=
  (domain ws.length d os.length).filter (fun z => cost ws os z ≡ r [ZMOD (p:ℤ)])

private theorem encode_inj {s t : List Sign} {x y : List Bool} (h : s.length=t.length)
    (he : encoded s x=encoded t y) : s=t ∧ x=y := by
  have a := congrArg (List.take s.length) he
  have b := congrArg (List.drop s.length) he
  have hs : (s.map signCode).length = s.length := by simp
  have ht : (t.map signCode).length = s.length := by simp [h]
  simp only [encoded,List.take_left' hs,List.take_left' ht] at a
  simp only [encoded,List.drop_left' hs,List.drop_left' ht] at b
  have hsg : Function.Injective signCode := by
    intro i j eq; cases i <;> cases j <;> simp_all [signCode]
  have hb : Function.Injective Bool.toNat := by intro i j eq; cases i <;> cases j <;> simp_all
  exact ⟨hsg.list_map a,hb.list_map b⟩

theorem bin_size (ws os : List ℕ) (p d : ℕ) [NeZero (modulus ws p)] (hd : d≤ws.length) (r : ℤ) :
    (bin ws os p d r).size = (fiber ws os p d r).card := by
  classical
  let B := bin ws os p d r
  let S := fiber ws os p d r
  have unique (z : S) : ∃! j, j<B.size ∧ decodePrepared B j=some (encoded z.val.1 z.val.2) := by
    have h := Finset.mem_filter.mp z.property
    exact (member_rank ws os p d hd r z.val h.1).mp h.2
  let pick (z : S) : Fin B.size := ⟨(unique z).exists.choose,(unique z).exists.choose_spec.1⟩
  have spec (z : S) : decodePrepared B (pick z).val=some (encoded z.val.1 z.val.2) :=
    (unique z).exists.choose_spec.2
  have length (z : S) : z.val.1.length=ws.length := ((mem_patterns ..).mp
    (List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp z.property).1).1)).1
  have bij : Function.Bijective pick := by
    constructor
    · intro z z' H
      have eq := (spec z).symm.trans ((congrArg (fun i : Fin B.size => decodePrepared B i.val) H).trans (spec z'))
      have h := encode_inj ((length z).trans (length z').symm) (Option.some.inj eq)
      exact Subtype.ext (Prod.ext h.1 h.2)
    · intro i
      obtain ⟨z,hz,hr,dec⟩ := total_decode ws os p d hd r i
      let z' : S := ⟨z,Finset.mem_filter.mpr ⟨hz,hr⟩⟩
      exact ⟨z', Fin.ext ((unique z').unique ⟨(pick z').isLt,spec z'⟩ ⟨i.isLt,dec⟩)⟩
  simpa [S,B] using (Fintype.card_congr (Equiv.ofBijective pick bij)).symm

private theorem label_sub (p : ℕ) (hp : 0<p) (j : Fin p) (t v : ℤ) :
    PrimeHash.residueLabel p p hp le_rfl (t-v)=j ↔ v ≡ t-j.val [ZMOD (p:ℤ)] := by
  have hj : PrimeHash.residueLabel p p hp le_rfl (j.val:ℤ)=j := by
    apply Fin.ext
    change (((j.val:ℤ)%(p:ℤ)).toNat) = j.val
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)]
    simp
  conv_lhs => rhs; rw [←hj]
  rw [PrimeHash.residueLabel_eq_iff]
  change (t-v ≡ j.val [ZMOD (p:ℤ)]) ↔ _
  constructor
  · intro h
    simpa using h.sub_left t
  · intro h
    simpa using h.sub_left t

theorem correction_size (ws os : List ℕ) (p d : ℕ) [NeZero (modulus ws p)]
    (hp : 0<p) (hd : d≤ws.length) (t : ℤ) (j : Fin p) :
    (bin ws os p d (t-j.val)).size = load (domain ws.length d os.length)
      (fun z => PrimeHash.residueLabel p p hp le_rfl (t-cost ws os z)) j := by
  rw [bin_size ws os p d hd]
  unfold fiber load
  congr 1
  ext z; simp only [Finset.mem_filter,label_sub]

/-- The capped dictionary supplies a concrete address of its array-backed
unranker returning a correction that reconstructs the given input. -/
theorem recoverable_address (ws os : List ℕ) (x y : List Bool) (d p w : ℕ)
    [NeZero (modulus ws p)] (hx : x.length=ws.length) (hy : y.length=os.length)
    (hp : 0<p) (hd : d≤ws.length) (j : Fin p)
    (hj : j ∈ acceptable ws x d (domain ws.length d os.length) (cost ws os)
      (fullValue ws os x y) p hp w (2^d*2^os.length)) :
    let target := fullValue ws os x y
    let b := bin ws os p d (target-j.val)
    b.size ≤ 8*w*(2^d*2^os.length) ∧
    ∃ u ∈ sphere x d, ∃ z ∈ domain ws.length d os.length, ∃ i < b.size,
      decodePrepared b i = some (encoded z.1 z.2) ∧
      PrimeHash.residueLabel p p hp le_rfl (selectedSum ws u)=j ∧
      (selectedSum ws u:ℤ)+cost ws os z=target ∧ restore u z.1=some x ∧ z.2=y := by
  dsimp only
  have capped := ((mem_acceptable ..).mp hj).2.2
  refine ⟨(correction_size ws os p d hp hd _ j).le.trans capped,?_⟩
  obtain ⟨u,hu,z,hz,huTag,hzTag,hx',hy',hval⟩ := retained_representation ws os x y d p w hx hy hp j hj
  have law := (member_rank ws os p d hd _ z hz).mp ((label_sub p hp j _ _).mp hzTag)
  obtain ⟨i,hi,dec⟩ := law.exists
  exact ⟨u,hu,z,hz,i,hi,dec,huTag,hval,hx',hy'⟩
end PESS.DictionaryAddress
