import Analysis.QRACMConcretePivotWord

/-! Flatten the exact pivot tables into one sparse captured index. A
quantum row selector enters the binary-search key, so a query uses one
binary search even when the selected row is in superposition. -/
namespace PESS.QRACMConcretePivotRows

open PivotAccess QRACMConcretePivotWord TableWordProgram

noncomputable section

def packedKey (width : ℕ) {t : ℕ} (i : Fin t) (v : ℤ) : ℤ :=
  (i.val:ℤ)*((width:ℤ)+1)+v

private theorem packed_lt {width t : ℕ} {a b : Fin t} {v u : ℤ}
    (ordered : a<b) (hi : v≤(width:ℤ)) (lo : 0≤u) :
    packedKey width a v < packedKey width b u := by
  have step : (a.val:ℤ)+1≤(b.val:ℤ) := by
    exact_mod_cast (show a.val+1≤b.val from ordered)
  have := mul_le_mul_of_nonneg_right step (show (0:ℤ)≤(width:ℤ)+1 by positivity)
  unfold packedKey
  nlinarith

private theorem packed_unique {width t : ℕ} {a b : Fin t} {v u : ℤ}
    (hva : 0≤v ∧ v≤(width:ℤ)) (hub : 0≤u ∧ u≤(width:ℤ))
    (h : packedKey width a v=packedKey width b u) : a=b ∧ v=u := by
  have e : a=b := by
    rcases lt_trichotomy a b with lt|eq|gt
    · exact (ne_of_lt (packed_lt lt hva.2 hub.1) h).elim
    · exact eq
    · exact (ne_of_lt (packed_lt gt hub.2 hva.1) h.symm).elim
  subst b
  exact ⟨rfl,add_left_cancel h⟩

variable {t : ℕ} (width : ℕ) (rows : Fin t → ExactIndex)

def entries : List (ℤ × Mask) :=
  (List.finRange t).flatMap fun i =>
    (rows i).entries.toList.map (fun x => (packedKey width i x.1,x.2))

def index : ExactIndex := ⟨Std.TreeMap.ofList (entries width rows),none⟩

private theorem finite_pairwise (t : ℕ) : (List.finRange t).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  simp

private theorem range_of_entries
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    (i : Fin t) (kv : ℤ × Mask) (mem : kv∈(rows i).entries.toList) :
    0≤kv.1 ∧ kv.1≤(width:ℤ) :=
  range i kv.1 kv.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)

private theorem ordered
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ)) :
    (entries width rows).Pairwise (fun a b => a.1<b.1) := by
  rw [entries,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    have h := Std.TreeMap.ordered_keys_toList (t:=(rows i).entries)
    apply h.imp
    intro a b hab
    unfold packedKey
    have hlt : a.1<b.1 := Int.compare_eq_lt.mp hab
    dsimp only
    omega
  · apply (finite_pairwise t).imp
    intro i j ij a ha b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact packed_lt ij (range_of_entries width rows range i u hu).2
      (range_of_entries width rows range j v hv).1

/-- Selection of a row and key agrees exactly with its stored map entry. -/
theorem lookup_eq
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    (i : Fin t) (v : ℤ) (hv : 0≤v ∧ v≤(width:ℤ)) :
    (index width rows).entries[packedKey width i v]?=(rows i).entries[v]? := by
  cases h : (rows i).entries[v]? with
  | none =>
    apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    intro mem
    obtain ⟨⟨k,x⟩,hm,hk⟩ := List.mem_map.mp mem
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨u,y⟩,hu,eq⟩ := List.mem_map.mp hj
    have same : packedKey width j u=packedKey width i v :=
      (congrArg Prod.fst eq).trans hk
    have hx : (rows j).entries[u]?=some y :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hu
    obtain ⟨he,hv'⟩ := packed_unique (range j u y hx) hv same
    subst j
    subst u
    rw [h] at hx
    contradiction
  | some x =>
    apply Std.TreeMap.getElem?_ofList_of_mem (k:=packedKey width i v) (by simp)
    · apply (ordered width rows range).imp
      intro a b lt
      simpa only [Int.compare_eq_eq] using ne_of_lt lt
    · apply List.mem_flatMap.mpr
      refine ⟨i,by simp,List.mem_map.mpr ?_⟩
      exact ⟨(v,x),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩

/-- The stored tree exposes exactly the already sorted packed entries.
The array builder can therefore consume the input list directly. -/
theorem toList_index_eq
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ)) :
    (index width rows).entries.toList=entries width rows := by
  let R := fun a b : ℤ × Mask => a.1<b.1
  let : Std.Antisymm R := ⟨fun a b ab ba => (lt_asymm ab ba).elim⟩
  let : Std.Irrefl R := ⟨fun a => lt_irrefl a.1⟩
  have a : ((index width rows).entries.toList).Pairwise R := by
    simpa only [R,Int.compare_eq_lt] using
      (Std.TreeMap.ordered_keys_toList (t:=(index width rows).entries))
  have b : (entries width rows).Pairwise R := ordered width rows range
  have unique : (entries width rows).Pairwise (fun a b => ¬compare a.1 b.1=.eq) :=
    b.imp (fun h => fun eq => (ne_of_lt h) (Int.compare_eq_eq.mp eq))
  apply List.Perm.eq_of_pairwise' a b
  apply (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr
  rintro ⟨k,x⟩
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro stored
    by_cases present : k∈(entries width rows).map Prod.fst
    · obtain ⟨⟨j,y⟩,seen,eq⟩ := List.mem_map.mp present
      change j=k at eq
      subst j
      have got := Std.TreeMap.getElem?_ofList_of_mem (by simp : compare k k=.eq) unique seen
      change (Std.TreeMap.ofList (entries width rows))[k]?=some x at stored
      rw [stored] at got
      obtain rfl := Option.some.inj got
      exact seen
    · have h : ((entries width rows).map Prod.fst).contains k=false := by
        rw [← Bool.not_eq_true,List.contains_iff_mem]
        exact present
      have got : (Std.TreeMap.ofList (entries width rows))[k]?=none :=
        Std.TreeMap.getElem?_ofList_of_contains_eq_false (cmp:=compare) h
      change (Std.TreeMap.ofList (entries width rows))[k]?=some x at stored
      rw [stored] at got
      contradiction
  · intro seen
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) unique seen

/-- The union remains sparse. Its materialized table has at most one entry
per pivot mask in the original bounded rows. -/
theorem cells_bound (S : ℕ) (each : ∀ i, (rows i).entries.keys.length≤S) :
    (index width rows).entries.keys.length≤t*S := by
  have own : (index width rows).entries.keys.length ≤ (entries width rows).length := by
    simpa only [index,Std.TreeMap.length_keys] using
      (Std.TreeMap.size_ofList_le (l:=entries width rows) (cmp:=compare))
  apply own.trans
  rw [entries,List.length_flatMap]
  simp only [List.length_map,Std.TreeMap.length_toList]
  have work (ls : List (Fin t)) :
      (ls.map (fun i => (rows i).entries.size)).sum≤ls.length*S := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      have bound : (rows i).entries.size≤S := by simpa only [Std.TreeMap.length_keys] using each i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  simpa only [List.length_finRange] using work (List.finRange t)


private theorem packed_range {width t : ℕ} (i : Fin t) {v : ℤ}
    (hv : 0≤v ∧ v≤(width:ℤ)) :
    0≤packedKey width i v ∧ packedKey width i v<(t:ℤ)*((width:ℤ)+1) := by
  unfold packedKey
  constructor
  · exact add_nonneg (by positivity) hv.1
  · have step : (i.val:ℤ)+1≤t := by exact_mod_cast i.isLt
    have mul := mul_le_mul_of_nonneg_right step (show (0:ℤ)≤(width:ℤ)+1 by positivity)
    nlinarith only [mul,hv.2]

theorem keys_fit
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    {w : ℕ} (wide : (t:ℤ)*((width:ℤ)+1)≤(2:ℤ)^(w-1)) :
    ∀ j : Fin (index width rows).entries.keys.length,
      SignedWord.Fits w (keys (index width rows))[j] := by
  intro j
  let k := (keys (index width rows))[j]
  have present : k∈(index width rows).entries.keys := by
    simpa only [k,keys_get] using
      List.getElem_mem (l:=(index width rows).entries.keys) (n:=j.val) (h:=j.isLt)
  have member : k∈(index width rows).entries := Std.TreeMap.mem_keys.mp present
  change k∈Std.TreeMap.ofList (entries width rows) at member
  have found := Std.TreeMap.mem_ofList.mp member
  rw [List.contains_iff_mem] at found
  obtain ⟨⟨k',x⟩,hm,hk⟩ := List.mem_map.mp found
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨v,u⟩,hu,he⟩ := List.mem_map.mp hi
  have loc := range_of_entries width rows range i (v,u) hu
  have eq : packedKey width i v=k := (congrArg Prod.fst he).trans hk
  have b := packed_range i loc
  have nonpos : -(2:ℤ)^(w-1)≤0 := neg_nonpos.mpr (by positivity)
  change SignedWord.Fits w k
  exact ⟨nonpos.trans (eq ▸ b.1),(eq ▸ b.2).trans_le wide⟩

/-- After packing the row number into the signed query key, one literal
captured-key program returns that row's original payload. -/
theorem code_value {w n : ℕ} (target : Fin n) (values : Fin n → BitVec w)
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    (i : Fin t) (v : ℤ) (hv : 0≤v ∧ v≤(width:ℤ))
    (wide : 1<w) (keyBound : (t:ℤ)*((width:ℤ)+1)≤(2:ℤ)^(w-1))
    (records : (index width rows).entries.keys.length+1<2^w)
    (input : values target=SignedWord.encode w (packedKey width i v)) :
    let D := QRACMConcretePivotWord.code (index width rows) w target
    D.code.eval values D.result=BitVec.ofNat w (packed (rows i).entries[v]?) := by
  have hs := packed_range i hv
  have nonpos : -(2:ℤ)^(w-1)≤0 := neg_nonpos.mpr (by positivity)
  have fit : SignedWord.Fits w (packedKey width i v) :=
    ⟨nonpos.trans hs.1,hs.2.trans_le keyBound⟩
  dsimp only
  rw [QRACMConcretePivotWord.code_value (index width rows) target values _ wide records
    (keys_fit width rows range keyBound) fit input,lookup_eq width rows range i v hv]


open SignedWordProgram

/-- An out-of-row query uses a negative sentinel, which cannot match any row. -/
def clampedKey (width : ℕ) {t : ℕ} (i : Fin t) (v : ℤ) : ℤ :=
  if 0≤v ∧ v≤(width:ℤ) then packedKey width i v else -1

def packCode {w n : ℕ} (width : ℕ) (slot query : Fin n) : Program w n (n+6) :=
  .step (.arithmetic (.const (BitVec.ofNat w (width+1)))) <|
  .step (.arithmetic (.less (old query 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.multiply (old slot 2) (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .step (.arithmetic (.add (fresh (n:=n) (k:=3) 2 (by decide)) (old query 3))) <|
  .step (.arithmetic (.const (SignedWord.encode w (-1)))) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=5) 1 (by decide))
    (fresh (n:=n) (k:=5) 3 (by decide)) (fresh (n:=n) (k:=5) 4 (by decide)))) <|
  .done _

def packOut {n : ℕ} : Fin (n+6) := fresh 5 (by decide)

private theorem compare_guard {w : ℕ} (hw : 0<w) (width : ℕ) (v : ℤ)
    (wide : width+1≤2^(w-1)) (hfit : SignedWord.Fits w v) :
    (SignedWord.encode w v).ult (BitVec.ofNat w (width+1)) =
      decide (0≤v ∧ v≤(width:ℤ)) := by
  have small := wide.trans_lt (SignedWord.half_lt hw)
  by_cases neg : v<0
  · have sign := SignedWord.sign_encode hw hfit
    unfold SignedWord.sign at sign
    rw [decide_eq_true neg] at sign
    have sf : (SignedWord.encode w v).ult (BitVec.ofNat w (2^(w-1))) = false := by
      cases eq : (SignedWord.encode w v).ult (BitVec.ofNat w (2^(w-1))) <;> simp_all
    have low : 2^(w-1)≤(SignedWord.encode w v).toNat := by
      simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SignedWord.half_lt hw),
        decide_eq_false_iff_not,not_lt] at sf
      exact sf
    have fail : ¬(SignedWord.encode w v).toNat<width+1 := by omega
    simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,fail,show ¬0≤v by omega]
  · have hpos : 0≤v := by omega
    have e : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hpos
    have hp : v.toNat<2^(w-1) := by
      rw [← e] at hfit
      exact_mod_cast hfit.2
    have hpt := hp.trans (SignedWord.half_lt hw)
    have cast : SignedWord.encode w v=BitVec.ofNat w v.toNat := by
      simpa only [SignedWord.encode,BitVec.ofInt_natCast] using congrArg (BitVec.ofInt w) e.symm
    rw [cast]
    have same : v.toNat<width+1 ↔ 0≤v ∧ v≤(width:ℤ) := by omega
    simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hpt,Nat.mod_eq_of_lt small,same]

theorem pack_compute {w n : ℕ} (hw : 0<w) (width : ℕ) (slot query : Fin n)
    (values : Fin n → BitVec w) (i : Fin t) (v : ℤ)
    (wide : width+1≤2^(w-1)) (vf : SignedWord.Fits w v)
    (hi : values slot=BitVec.ofNat w i.val) (hk : values query=SignedWord.encode w v) :
    (packCode width slot query).eval values packOut=SignedWord.encode w (clampedKey width i v) := by
  have si : BitVec.ofNat w i.val=SignedWord.encode w i.val := by simp [SignedWord.encode]
  have sw : BitVec.ofNat w (width+1)=SignedWord.encode w ((width:ℤ)+1) := by
    have e : ((width+1:ℕ):ℤ)=(width:ℤ)+1 := by push_cast; rfl
    rw [← e,SignedWord.encode,BitVec.ofInt_natCast]
  simp only [packCode,packOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),snoc_fresh (n:=n) (k:=5),
    old_zero,Nat.reduceLT,↓reduceDIte,hi,hk,booleanWord_lsb hw]
  rw [compare_guard hw width v wide vf,si,sw,SignedWord.encode_mul,SignedWord.encode_add]
  by_cases h : 0≤v ∧ v≤(width:ℤ) <;> simp [h,clampedKey,packedKey]


private theorem no_entry_negative
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    {v : ℤ} (negative : v<0) :
    (index width rows).entries[v]?=none := by
  apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
  rw [← Bool.not_eq_true,List.contains_iff_mem]
  intro mem
  obtain ⟨⟨k,x⟩,hm,hk⟩ := List.mem_map.mp mem
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨u,y⟩,hu,he⟩ := List.mem_map.mp hi
  have loc := range_of_entries width rows range i (u,y) hu
  have eq : packedKey width i u=v := (congrArg Prod.fst he).trans hk
  have h : 0≤packedKey width i u := (packed_range i loc).1
  omega

def rowCode {w n : ℕ} (width : ℕ) (rows : Fin t → ExactIndex) (slot query : Fin n) :
    SignedKeyWordProgram.Code w n :=
  let seek := QRACMConcretePivotWord.code (index width rows) w (packOut (n:=n))
  ⟨seek.out,(packCode width slot query).append seek.code,seek.result⟩

/-- The selected row is computed from its input register, including cases
where the signed pivot target is outside the entire row domain. -/
theorem rowCode_correct {w n : ℕ} (slot query : Fin n) (values : Fin n → BitVec w)
    (range : ∀ i v x, (rows i).entries[v]?=some x → 0≤v ∧ v≤(width:ℤ))
    (i : Fin t) (v : ℤ) (vf : SignedWord.Fits w v)
    (wide : 1<w) (keyBound : (t:ℤ)*((width:ℤ)+1)≤(2:ℤ)^(w-1))
    (records : (index width rows).entries.keys.length+1<2^w)
    (hi : values slot=BitVec.ofNat w i.val) (hk : values query=SignedWord.encode w v) :
    let D := rowCode (w:=w) width rows slot query
    D.code.eval values D.result=BitVec.ofNat w (packed (rows i).entries[v]?) := by
  let values' := (packCode width slot query).eval values
  have wpos : 0<w := by omega
  have fit : width+1≤2^(w-1) := by
    have tpos : 0<t := Nat.zero_lt_of_lt i.isLt
    have nat : t*(width+1)≤2^(w-1) := by exact_mod_cast keyBound
    exact (Nat.le_mul_of_pos_left _ tpos).trans nat
  have h := pack_compute wpos width slot query values i v fit vf hi hk
  change values' packOut=SignedWord.encode w (clampedKey width i v) at h
  simp only [rowCode,Program.eval_append]
  change ((QRACMConcretePivotWord.code (index width rows) w packOut).code.eval values'
    (QRACMConcretePivotWord.code (index width rows) w packOut).result)=_
  by_cases hv : 0≤v ∧ v≤(width:ℤ)
  · rw [clampedKey,ite_eq_left hv] at h
    exact code_value width rows packOut values' range i v hv wide keyBound records h
  · rw [clampedKey,ite_eq_right hv] at h
    have inside : SignedWord.Fits w (-1) := by
      have lo : (1:ℤ)≤2^(w-1) := one_le_pow₀ (by decide)
      exact ⟨by linarith, by linarith⟩
    rw [QRACMConcretePivotWord.code_value (index width rows) packOut values' (-1) wide records
      (keys_fit width rows range keyBound) inside h, no_entry_negative width rows range (by norm_num)]
    have absent : (rows i).entries[v]?=none := by
      by_contra hb
      obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hb
      exact hv (range i v x hx)
    rw [absent]

theorem rowCode_steps {w n : ℕ} (slot query : Fin n) :
    (rowCode (w:=w) width rows slot query).code.steps=
      26*((index width rows).entries.keys.length.log2+1)+10 := by
  simp only [rowCode,Program.steps_append,packCode,Program.steps,QRACMConcretePivotWord.steps]
  omega

theorem rowCode_records {w n : ℕ} (slot query : Fin n) :
    (rowCode (w:=w) width rows slot query).code.capturedRecords=
      (index width rows).entries.keys.length*((index width rows).entries.keys.length.log2+2)+1 := by
  simp only [rowCode,Program.capturedRecords_append,packCode,Program.capturedRecords,Op.capturedRecords,
    QRACMConcretePivotWord.records,zero_add]


open CorrectionAccess

/-- All row promises needed by the packed program hold for the actual
bounded pivot enumerations. -/
def pivotRows (ws : List ℕ) (p d w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) (j : Fin t) : ExactIndex :=
  PivotAccess.index ws (enumerate (pivotBins ws p (tape j)) (pivotCap ws.length d w))

theorem pivot_range (ws : List ℕ) (p d w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) (j : Fin t) (v : ℤ) (x : Mask)
    (h : (pivotRows ws p d w tape j).entries[v]?=some x) :
    0≤v ∧ v≤(ws.sum:ℤ) := by
  let row := pivotRows ws p d w tape j
  have mem : v∈row.entries.keys := Std.TreeMap.mem_keys.mpr
    ((Std.TreeMap.getElem?_eq_some_iff.mp h).1)
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem mem
  let k : Fin row.entries.keys.length := ⟨i,hi⟩
  have equal : (keys row)[k]=v := by
    simpa only [keys_get,k] using he
  rw [← equal]
  exact pivot_key_range ws _ k

theorem pivot_cells (ws : List ℕ) (p d w : ℕ) [NeZero (modulus [] p)]
    {t : ℕ} (tape : Fin t → Fin p) :
    (index ws.sum (pivotRows ws p d w tape)).entries.keys.length≤t*pivotCap ws.length d w := by
  apply cells_bound
  intro i
  exact (pivot_row_size ws _).trans (enumeration_cap ..)

end
end PESS.QRACMConcretePivotRows
