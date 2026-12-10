import Analysis.QRACMConcreteTable

/-! Count live residue addresses by their decoded pivot and correction.
Canonical residue labels prevent counting padded aliases. -/
namespace PESS.QRACMConcreteLiveCount

open scoped BigOperators
open PivotAccess CorrectionAccess CorrectionRank CountingEncoding DictionaryWords
open PESSProof.Dictionary PESSProof.Integer PaperPivotLabels PaperBirthday ResidueFamily QRACMConcreteTable

set_option maxHeartbeats 3000000
set_option maxRecDepth 2500

noncomputable section

private theorem restore_difference {u : List Bool} {s : List Sign} {x : List Bool}
    (h : restore u s = some x) : difference x u = s := by
  induction u generalizing s x with
  | nil =>
    cases s with
    | nil =>
      have hx : ([]:List Bool)=x := by simpa [restore] using h
      subst x
      rfl
    | cons a t => simp [restore] at h
  | cons b u ih =>
    cases s with
    | nil => simp [restore] at h
    | cons a t =>
      cases b <;> cases a <;> simp only [restore,Option.map_eq_some_iff] at h
      all_goals
        first
        | contradiction
        | obtain ⟨w,hw,rfl⟩ := h
          simp [difference,ih hw]

private theorem distance_comm (x y : Mask) : dist x y = dist y x := by
  unfold PESSProof.Dictionary.dist
  congr 1
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => cases a <;> cases b <;> simp [xorWord,ih]

private theorem stored_word {key : Mask → ℤ} {xs : List Mask} {v : ℤ} {u : Mask}
    (found : (representativeTable key xs)[v]?=some u) : u∈xs ∧ key u=v := by
  induction xs with
  | nil => simp [representativeTable] at found
  | cons x xs ih =>
    rw [representativeTable,Std.TreeMap.getElem?_insert] at found
    by_cases h : key x=v
    · have he : x=u := by simpa [h] using found
      subst u
      exact ⟨by simp,h⟩
    · have hc : compare (key x) v ≠ .eq := by simpa using h
      obtain ⟨hu,he⟩ := ih (by simpa only [hc,↓reduceIte] using found)
      exact ⟨List.mem_cons_of_mem _ hu,he⟩

private theorem stored_size (key : Mask → ℤ) (xs : List Mask) :
    (representativeTable key xs).size≤xs.length := by
  induction xs with
  | nil => simp [representativeTable]
  | cons x xs ih =>
    exact (Std.TreeMap.size_insert_le (t:=representativeTable key xs) (k:=key x) (v:=x)).trans
      (Nat.succ_le_succ ih)

variable {ws os : List ℕ} (C : Parameters ws os) (w : C.Settings)

private instance firstNeZero : NeZero (modulus ws w.1.1.val) := C.modulusNe w.1
private instance emptyNeZero : NeZero (modulus [] w.1.1.val) := C.emptyNe w.1

abbrev slotPivots (i : Fin C.labels) :=
  enumerate (pivotBins ws w.1.1.val (w.1.2 i)) (pivotCap ws.length C.d C.w)

abbrev slotIndex (i : Fin C.labels) := index ws (slotPivots C w i)

abbrev slotBin (i : Fin C.labels) (v : Fin C.cap) :=
  bin ws os w.1.1.val C.d ((v.val:ℤ)-(w.1.2 i).val)

abbrev bucketFor (i : Fin C.labels) (v : Fin C.cap) (z : Code) :=
  ResidueBuckets.bucket (ResidueBuckets.build w.2.val (slotIndex C w i).entries.keys)
    (((v.val:ℤ)-cost ws os z)%(w.2.val:ℤ))

/-- The particular pivot word and correction consumed by a valid read. -/
structure Trace (v : Fin C.cap) (i : Fin C.labels) (j : Fin C.corrections) (k : Fin C.T)
    (ab : MaskPair) where
  pivot : ℤ
  word : Mask
  corr : Code
  wordFound : (slotIndex C w i).entries[pivot]?=some word
  pivotFound : (bucketFor C w i v corr)[k.val]?=some pivot
  corrMem : corr∈domain ws.length C.d os.length
  corrKey : cost ws os corr ≡ (v.val:ℤ)-(w.1.2 i).val [ZMOD (w.1.1.val:ℤ)]
  corrBound : j.val<(slotBin C w i v).size
  corrFound : decodePrepared (slotBin C w i v) j.val=some (encoded corr.1 corr.2)
  restored : restore word corr.1=some ab.1
  outside : corr.2=ab.2

private theorem trace_nonempty (v : Fin C.cap) (i : Fin C.labels) (j : Fin C.corrections)
    (k : Fin C.T) (ab : MaskPair) (decoded : C.decode w v (C.coordinates ((i,j),k))=some ab) :
    Nonempty (Trace C w v i j k ab) := by
  rw [C.decode_slot] at decoded
  change ResidueQuery.read ws os (slotIndex C w i)
    (ResidueBuckets.build w.2.val (slotIndex C w i).entries.keys)
      (slotBin C w i v) C.corrections j.val w.2.val C.T k.val (w.1.1.val*w.2.val) v.val = some ab at decoded
  unfold ResidueQuery.read at decoded
  split at decoded
  next admissible =>
    obtain ⟨out,hcalc,hvalid⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨ns,hns,hr⟩ := Option.bind_eq_some_iff.mp hcalc
    obtain ⟨z,hz,hkey,he⟩ := total_decode ws os w.1.1.val C.d C.distance
      ((v.val:ℤ)-(w.1.2 i).val) ⟨j.val,admissible.2⟩
    have lengthZ : z.1.length=ws.length :=
      ((mem_patterns ..).mp (List.mem_toFinset.mp (Finset.mem_product.mp hz).1)).1
    rw [he] at hns
    have same := Option.some.inj hns
    subst ns
    simp only [unpack_encoded ws.length z lengthZ] at hr
    obtain ⟨u,hu,restoration⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨x,hrestore,hout⟩ := Option.bind_eq_some_iff.mp restoration
    have hxy : (x,z.2)=out := Option.some.inj hout
    have same : out=ab := by
      unfold ResidueQuery.validate at hvalid
      split at hvalid
      · exact Option.some.inj hvalid
      · contradiction
    rw [same] at hxy
    have hrx : x=ab.1 := congrArg Prod.fst hxy
    have hry : z.2=ab.2 := congrArg Prod.snd hxy
    unfold ResidueBuckets.lookup at hu
    dsimp only at hu
    split at hu
    · contradiction
    · obtain ⟨v',hget,hv'⟩ := Option.bind_eq_some_iff.mp hu
      exact ⟨⟨v',u,z,hv',hget,hz,hkey,admissible.2,he,hrx ▸ hrestore,hry⟩⟩
  next => simp at decoded

noncomputable def trace (v : Fin C.cap) (a : Address C) (ab : MaskPair)
    (decoded : C.decode w v a=some ab) :
    let pos := C.coordinates.symm a
    Trace C w v pos.1.1 pos.1.2 pos.2 ab := by
  let pos := C.coordinates.symm a
  exact Classical.choice (trace_nonempty C w v pos.1.1 pos.1.2 pos.2 ab (by simpa [pos] using decoded))

theorem trace_sphere (v : Fin C.cap) (i : Fin C.labels) (j : Fin C.corrections)
    (k : Fin C.T) (ab : MaskPair) (t : Trace C w v i j k ab)
    (len : ab.1.length=ws.length) : ab.1 ∈ sphere t.word C.d := by
  have wu := (stored_word t.wordFound).1
  have wl := ((enumerate_iff ws w.1.1.val (C.primeP _ w.1.1.property).pos (w.1.2 i) _ t.word).mp wu).2.1
  have same := restore_difference t.restored
  have ds := (actual_difference ab.1 t.word (len.trans wl.symm)).2.1
  rw [same] at ds
  have inside := ((mem_patterns ..).mp (List.mem_toFinset.mp (Finset.mem_product.mp t.corrMem).1)).2
  have distance : dist t.word ab.1=C.d := (distance_comm ..).trans (ds.symm.trans inside)
  simp [sphere,(mem_masks_iff _ _).mpr len,wl,distance]


private theorem trace_unique (v v' : Fin C.cap) (i i' : Fin C.labels) (j j' : Fin C.corrections)
    (k k' : Fin C.T) (ab ab' : MaskPair)
    (t : Trace C w v i j k ab) (t' : Trace C w v' i' j' k' ab')
    (sameV : v=v') (sameI : i=i') (sameAB : ab=ab') (sameWord : t.word=t'.word) :
    j=j' ∧ k=k' := by
  subst v'
  subst i'
  subst ab'
  have corrEq : t.corr=t'.corr := by
    refine Prod.ext ?_ (t.outside.trans t'.outside.symm)
    have h := restore_difference t.restored
    have h' := restore_difference t'.restored
    rw [← sameWord] at h'
    exact h.symm.trans h'
  have jEq : j=j' := by
    apply Fin.ext
    have unique := (member_rank ws os w.1.1.val C.d C.distance
      ((v.val:ℤ)-(w.1.2 i).val) t.corr t.corrMem).mp t.corrKey
    exact unique.unique ⟨t.corrBound,t.corrFound⟩
      ⟨t'.corrBound,by simpa only [corrEq] using t'.corrFound⟩
  have kEq : k=k' := by
    apply Fin.ext
    have he := (stored_word t.wordFound).2
    have he' := (stored_word t'.wordFound).2
    rw [← sameWord] at he'
    have pivotEq : t.pivot=t'.pivot := he.symm.trans he'
    let b := bucketFor C w i v t.corr
    have hb : b.toList.Nodup := by
      unfold b bucketFor
      rw [ResidueBuckets.bucket_spec,List.nodup_reverse]
      exact ((slotIndex C w i).entries.nodup_keys).filter _
    have h1 : b[k.val]?=some t.pivot := t.pivotFound
    have h2 : b[k'.val]?=some t.pivot := by simpa only [b,corrEq,pivotEq] using t'.pivotFound
    obtain ⟨kLt,kVal⟩ := Array.getElem?_eq_some_iff.mp h1
    obtain ⟨k'Lt,k'Val⟩ := Array.getElem?_eq_some_iff.mp h2
    have ka : k.val<b.toList.length := by simpa using kLt
    have kb : k'.val<b.toList.length := by simpa using k'Lt
    apply (hb.getElem_inj_iff (hi:=ka) (hj:=kb)).mp
    rw [Array.getElem_toList,Array.getElem_toList,kVal,k'Val]
  exact ⟨jEq,kEq⟩

private def Canonical (v : Fin C.cap) (a : Address C) (ab : MaskPair) : Prop :=
  C.decode w v a=some ab ∧ v=productLabel C.primeP C.primeR C.upper w (fullKey ws os ab)

private def liveSet : Finset (Fin C.cap × Address C) := by
  classical
  exact Finset.univ.filter (fun probe => ∃ ab, Canonical C w probe.1 probe.2 ab)

private theorem canonical (z : liveSet C w) : ∃ ab, Canonical C w z.val.1 z.val.2 ab := by
  classical
  exact (Finset.mem_filter.mp z.property).2

private def ab (z : liveSet C w) : MaskPair := (canonical C w z).choose

private theorem ab_canonical (z : liveSet C w) : Canonical C w z.val.1 z.val.2 (ab C w z) :=
  (canonical C w z).choose_spec

private abbrev coords (z : liveSet C w) := C.coordinates.symm z.val.2

private def ofLive (z : liveSet C w) :=
  trace C w z.val.1 z.val.2 (ab C w z) (ab_canonical C w z).1

private abbrev Stored (i : Fin C.labels) := (slotPivots C w i).toFinset

/-- A live probe specifies one stored pivot, one word on its Hamming sphere,
and one outside input word. -/
private abbrev Records :=
  Σ i : Fin C.labels, Σ u : Stored C w i, (sphere u.val C.d) × (inputs os)

private def record (z : liveSet C w) : Records C w :=
  let t := ofLive C w z
  let len := C.decode_sound w z.val.1 z.val.2 (ab_canonical C w z).1
  ⟨(coords C w z).1.1, ⟨t.word,List.mem_toFinset.mpr (stored_word t.wordFound).1⟩,
    ⟨(ab C w z).1, trace_sphere C w z.val.1 (coords C w z).1.1
      (coords C w z).1.2 (coords C w z).2 (ab C w z) t len.1⟩,
    ⟨(ab C w z).2, mem_inputs.mpr len.2⟩⟩

private theorem record_injective : Function.Injective (record C w) := by
  intro u v same
  let proj (z : Records C w) : Fin C.labels × Mask × MaskPair :=
    (z.1,z.2.1.val,(z.2.2.1.val,z.2.2.2.val))
  have base := congrArg proj same
  have eqI₁ : (coords C w u).1.1=(coords C w v).1.1 :=
    congrArg (fun z : Fin C.labels × Mask × MaskPair => z.1) base
  have eqW : (ofLive C w u).word=(ofLive C w v).word :=
    congrArg (fun z : Fin C.labels × Mask × MaskPair => z.2.1) base
  have eqAB : ab C w u=ab C w v :=
    congrArg (fun z : Fin C.labels × Mask × MaskPair => z.2.2) base
  have eqV : u.val.1=v.val.1 := by
    calc
      _ = productLabel C.primeP C.primeR C.upper w (fullKey ws os (ab C w u)) :=
        (ab_canonical C w u).2
      _ = _ := by rw [eqAB,← (ab_canonical C w v).2]
  obtain ⟨jEq,kEq⟩ := trace_unique C w u.val.1 v.val.1 (coords C w u).1.1 (coords C w v).1.1
    (coords C w u).1.2 (coords C w v).1.2 (coords C w u).2 (coords C w v).2
    (ab C w u) (ab C w v) (ofLive C w u) (ofLive C w v) eqV eqI₁ eqAB eqW
  exact Subtype.ext (Prod.ext eqV (C.coordinates.symm.injective (Prod.ext (Prod.ext eqI₁ jEq) kEq)))

private theorem sphere_card (u : Mask) : (sphere u C.d).card=u.length.choose C.d := by
  unfold sphere
  rw [List.toFinset_card_of_nodup ((masks_nodup _).filter _),← List.countP_eq_length_filter,
    sphere_count,binom_eq_choose]

private theorem records_bound :
    Fintype.card (Records C w) ≤ C.labels*pivotCap ws.length C.d C.w*ws.length.choose C.d*2^os.length := by
  simp only [Records,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,input_count]
  calc
    _ ≤ ∑ _i : Fin C.labels, pivotCap ws.length C.d C.w*(ws.length.choose C.d*2^os.length) := by
      apply Finset.sum_le_sum
      intro i _
      have hcap : (Stored C w i).card≤pivotCap ws.length C.d C.w :=
        (List.toFinset_card_le _).trans (enumeration_cap ..)
      have hlen (u : Stored C w i) : u.val.length=ws.length :=
        ((enumerate_iff ws w.1.1.val (C.primeP _ w.1.1.property).pos (w.1.2 i) _ u.val).mp
          (List.mem_toFinset.mp u.property)).2.1
      calc
        _ = ∑ _u : Stored C w i, ws.length.choose C.d*2^os.length := by
          apply Finset.sum_congr rfl
          intro u _
          rw [sphere_card C,hlen u]
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ hcap
    _ = _ := by simp [Nat.mul_assoc]

theorem canonical_count : (liveSet C w).card ≤ 32000*C.w^2*Population ws os := by
  have h := Fintype.card_le_of_injective (record C w) (record_injective C w)
  rw [Fintype.card_coe] at h
  apply h.trans
  apply (records_bound C w).trans
  have cap := Nat.div_mul_le_self (8*C.w*2^ws.length) (ws.length.choose C.d)
  simp only [Population,pow_add]
  calc
    _ = (4000*C.w)*((pivotCap ws.length C.d C.w)*ws.length.choose C.d)*2^os.length := by ring
    _ ≤ (4000*C.w)*(8*C.w*2^ws.length)*2^os.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
    _ = _ := by ring


open DenseBin SearchExecution in
theorem live_sum_bound (capEq : C.cap=4*BlockSize ws) :
    (∑ v : Fin (4*BlockSize ws), markedCount (fun a => (readResidue C capEq (w,v) a).isSome)) ≤
      32000*C.w^2*Population ws os := by
  classical
  let S := Finset.univ.filter (fun z : Fin (4*BlockSize ws) × Address C =>
    (readResidue C capEq (w,z.1) z.2).isSome)
  have size : (∑ v : Fin (4*BlockSize ws), markedCount (fun a => (readResidue C capEq (w,v) a).isSome))
      = S.card := by
    simp only [S,markedCount,Finset.card_filter,Fintype.sum_prod_type]
  let f (z : Fin (4*BlockSize ws) × Address C) : Fin C.cap × Address C :=
    (Fin.cast capEq.symm z.1,z.2)
  have fi : Function.Injective f := by
    intro x y he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : Fin C.cap × Address C => z.1.val) he
    · exact congrArg (fun z : Fin C.cap × Address C => z.2) he
  rw [size,← Finset.card_image_of_injective S fi]
  apply le_trans _ (canonical_count C w)
  apply Finset.card_le_card
  intro probe hprobe
  obtain ⟨⟨v,a⟩,hmem,rfl⟩ := Finset.mem_image.mp hprobe
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hmem).2
  obtain ⟨ab,hd,rest⟩ := Option.bind_eq_some_iff.mp hx
  change (if label C capEq w (natKey ws os ab)=v then encode ws os ab else none)=some x at rest
  split at rest
  next guard =>
    have hv : Fin.cast capEq.symm v =
        productLabel C.primeP C.primeR C.upper w (fullKey ws os ab) := by
      rw [intKey]
      apply Fin.ext
      exact congrArg (fun y : Fin (4*BlockSize ws) => y.val) guard.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,hd,hv⟩
  next => contradiction

open DenseBin SearchExecution in
/-- Uniform padding turns the per-table bound into the needed mean without a
factor of `2^d`. -/
theorem live_mean (capEq : C.cap=4*BlockSize ws) :
    (HashMoments.withUniformLabel (T:=Fin (4*BlockSize ws)) (tables C)).expect
      (fun z => (markedCount (fun a => (readResidue C capEq z a).isSome):ℝ)) ≤
      (8000:ℝ)*C.w^2*Population ws os/BlockSize ws := by
  let _ : Nonempty (Fin (4*BlockSize ws)) := ⟨⟨0,by unfold BlockSize; positivity⟩⟩
  rw [HashMoments.expect_uniform_label (tables C) (fun u v =>
    (markedCount (fun a => (readResidue C capEq (u,v) a).isSome):ℝ)),Fintype.card_fin]
  have sum_bound (u : C.Settings) :
      (∑ v : Fin (4*BlockSize ws), (markedCount (fun a => (readResidue C capEq (u,v) a).isSome):ℝ)) ≤
        (32000:ℝ)*C.w^2*Population ws os := by
    exact_mod_cast live_sum_bound C u capEq
  have cmp := (tables C).expect_mono sum_bound
  rw [Law.expect_const] at cmp
  calc
    _ ≤ _ := div_le_div_of_nonneg_right cmp (by positivity)
    _ = _ := by push_cast; ring

end
end PESS.QRACMConcreteLiveCount
