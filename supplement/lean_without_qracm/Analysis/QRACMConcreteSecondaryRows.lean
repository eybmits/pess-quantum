import Analysis.QRACMConcreteOrderedCapture

/-! The second-prime bucket rank is another sparse ordinary key. Construct
at most one record per stored pivot key, after rejecting oversized buckets.
Its coherent lookup can then use the same captured row program. -/
namespace PESS.QRACMConcreteSecondaryRows

open PivotAccess ResidueBuckets
noncomputable section

def coord (r cap : ℕ) (v : ℤ) (i : ℕ) : ℤ := (v%(r:ℤ))*(cap:ℤ)+i

private theorem coord_inj {r cap i j : ℕ} {u v : ℤ}
    (hi : i<cap) (hj : j<cap) (he : coord r cap u i=coord r cap v j) :
    u%(r:ℤ)=v%(r:ℤ) ∧ i=j := by
  have hp : (0:ℤ)<cap := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hi0 : (0:ℤ) ≤ i := by positivity
  have hj0 : (0:ℤ) ≤ j := by positivity
  have hu : (i:ℤ)<cap := by exact_mod_cast hi
  have hv : (j:ℤ)<cap := by exact_mod_cast hj
  unfold coord at he
  have h := congrArg (·%(cap:ℤ)) he
  rw [Int.mul_add_emod_self_right,Int.mul_add_emod_self_right,
    Int.emod_eq_of_lt hi0 hu,Int.emod_eq_of_lt hj0 hv] at h
  obtain rfl : i=j := by exact_mod_cast h
  have eq := add_right_cancel he
  exact ⟨mul_right_cancel₀ hp.ne' eq,rfl⟩

variable (row : ExactIndex) (r cap : ℕ)

def bucketAt (v : ℤ) := bucket (build r row.entries.keys) (v%(r:ℤ))

private theorem bucket_keys {v u : ℤ} :
    u ∈ (bucketAt row r v).toList ↔ u∈row.entries.keys ∧ u%(r:ℤ)=v%(r:ℤ) := by
  rw [bucketAt,bucket_spec,List.mem_reverse,List.mem_filter]
  simp

private theorem bucket_sub {v u : ℤ} {i : ℕ} (h : (bucketAt row r v)[i]?=some u) :
    u∈row.entries.keys ∧ u%(r:ℤ)=v%(r:ℤ) := by
  apply (bucket_keys row r).mp
  apply List.mem_of_getElem?
  simpa only [Array.getElem?_toList] using h

private theorem bucket_nodup (v : ℤ) : (bucketAt row r v).toList.Nodup := by
  rw [bucketAt,bucket_spec,List.nodup_reverse]
  exact row.entries.nodup_keys.filter _

private def depositIn (bins : Bins) (v : ℤ) : Option (ℤ × Mask) :=
  let b := bucket bins (v%(r:ℤ))
  if b.size≤cap then
    (row.entries[v]?).map (fun x => (coord r cap v (b.toList.idxOf v),x))
  else none

private abbrev deposit (v : ℤ) := depositIn row r cap (build r row.entries.keys) v

private theorem deposit_spec {v : ℤ} {kv : ℤ × Mask}
    (h : deposit row r cap v=some kv) :
    (bucketAt row r v).size≤cap ∧ row.entries[v]?=some kv.2 ∧
      kv.1=coord r cap v ((bucketAt row r v).toList.idxOf v) := by
  change (if (bucketAt row r v).size≤cap then
    (row.entries[v]?).map (fun x => (coord r cap v ((bucketAt row r v).toList.idxOf v),x))
    else none)=some kv at h
  split at h
  · next bound =>
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨bound,hx,rfl⟩
  · contradiction

private theorem found_idx {v : ℤ} (hm : v∈row.entries.keys) :
    (bucketAt row r v)[(bucketAt row r v).toList.idxOf v]?=some v := by
  have here : v∈(bucketAt row r v).toList := (bucket_keys row r).mpr ⟨hm,rfl⟩
  simpa only [Array.getElem?_toList] using List.getElem?_idxOf here

private theorem idx_in_bounds {v : ℤ} (hm : v∈row.entries.keys) :
    (bucketAt row r v).toList.idxOf v < (bucketAt row r v).size := by
  have here : v∈(bucketAt row r v).toList := (bucket_keys row r).mpr ⟨hm,rfl⟩
  simpa only [Array.length_toList] using List.idxOf_lt_length_of_mem here

def entries : List (ℤ × Mask) :=
  let keys := row.entries.keys
  let bins := build r keys
  keys.filterMap (depositIn row r cap bins)

/-- Visiting the ordered primary records supplies each mask directly. -/
theorem entries_via_payload : entries row r cap = row.entries.toList.filterMap (fun x =>
    let b := bucketAt row r x.1
    if b.size≤cap then some (coord r cap x.1 (b.toList.idxOf x.1),x.2) else none) := by
  have list (ls : List (ℤ × Mask)) (h : ∀ x∈ls,row.entries[x.1]?=some x.2) :
      (ls.map Prod.fst).filterMap (deposit row r cap) = ls.filterMap (fun x =>
        let b := bucketAt row r x.1
        if b.size≤cap then some (coord r cap x.1 (b.toList.idxOf x.1),x.2) else none) := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      have head := h x (by simp)
      have tail := ih (fun y hy => h y (by simp [hy]))
      change row.entries[x.1]?=some x.2 at head
      simp only [List.map_cons,List.filterMap_cons,tail,deposit,depositIn,bucketAt,head,Option.map_some]
      rfl
  change row.entries.keys.filterMap (deposit row r cap)=_
  rw [← Std.TreeMap.map_fst_toList_eq_keys]
  apply list
  intro x seen
  exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp seen

private theorem distinct : (entries row r cap).Pairwise (fun a b => ¬compare a.1 b.1=.eq) := by
  apply List.Pairwise.filterMap _ _ row.entries.nodup_keys
  intro u v ne a ha b hb
  obtain ⟨sa,ua,ka⟩ := deposit_spec row r cap ha
  obtain ⟨sb,vb,kb⟩ := deposit_spec row r cap hb
  have mu := Std.TreeMap.mem_keys.mpr ((Std.TreeMap.getElem?_eq_some_iff.mp ua).1)
  have mv := Std.TreeMap.mem_keys.mpr ((Std.TreeMap.getElem?_eq_some_iff.mp vb).1)
  intro eq
  have equal := Int.compare_eq_eq.mp eq
  rw [ka,kb] at equal
  obtain ⟨res,rank⟩ := coord_inj
    ((idx_in_bounds row r mu).trans_le sa) ((idx_in_bounds row r mv).trans_le sb) equal
  have same : bucketAt row r u=bucketAt row r v := by unfold bucketAt; rw [res]
  have entered := found_idx row r mu
  rw [rank] at entered
  change (bucketAt row r u)[(bucketAt row r v).toList.idxOf v]?=some u at entered
  rw [same,found_idx row r mv] at entered
  exact ne (Option.some.inj entered).symm

theorem entries_pairwise : (entries row r cap).Pairwise (fun a b => a.1≠b.1) := by
  simpa only [Int.compare_eq_eq] using distinct row r cap

def secondary : ExactIndex := ⟨Std.TreeMap.ofList (entries row r cap),none⟩

private theorem entry_spec {v : ℤ} {k : ℕ} (hk : k<cap) (x : Mask) :
    (coord r cap v k,x) ∈ entries row r cap ↔
      lookup row (build r row.entries.keys) r cap k v=some x := by
  constructor
  · intro hm
    obtain ⟨u,hu,dep⟩ := List.mem_filterMap.mp hm
    obtain ⟨small,stored,key⟩ := deposit_spec row r cap dep
    obtain ⟨congrVal,rank⟩ := coord_inj ((idx_in_bounds row r hu).trans_le small) hk key.symm
    have same : bucketAt row r u=bucketAt row r v := by unfold bucketAt; rw [congrVal]
    have numeric := found_idx row r hu
    change (bucketAt row r u)[(bucketAt row r u).toList.idxOf u]?=some u at numeric
    rw [rank,same] at numeric
    change (if (bucketAt row r v).size>cap then none else
      ((bucketAt row r v)[k]?).bind (fun j => row.entries[j]?))=some x
    rw [same] at small
    simp [Nat.not_lt.mpr small,numeric,stored]
  · intro he
    change (if (bucketAt row r v).size>cap then none else
      ((bucketAt row r v)[k]?).bind (fun j => row.entries[j]?))=some x at he
    by_cases tooBig : (bucketAt row r v).size>cap
    · simp [tooBig] at he
    rw [ite_eq_right tooBig] at he
    obtain ⟨u,read,store⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hu,congrVal⟩ := bucket_sub row r read
    have same : bucketAt row r u=bucketAt row r v := by unfold bucketAt; rw [congrVal]
    have index : (bucketAt row r v).toList.idxOf u=k := by
      have fromList : (bucketAt row r v).toList[k]?=some u := by
        simpa only [Array.getElem?_toList] using read
      obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp fromList
      rw [← value]
      exact (bucket_nodup row r v).idxOf_getElem k bound
    refine List.mem_filterMap.mpr ⟨u,hu,?_⟩
    change (if (bucketAt row r u).size≤cap then
      (row.entries[u]?).map (fun x => (coord r cap u ((bucketAt row r u).toList.idxOf u),x))
      else none)=_
    rw [same,ite_eq_left (le_of_not_gt tooBig),store,Option.map_some,index]
    simp [coord,congrVal]

/-- Every checked second-prime rank returns the original stored pivot mask
through the new sparse key, including rejected and missing buckets. -/
theorem lookup_eq (v : ℤ) (k : ℕ) (hk : k<cap) :
    (secondary row r cap).entries[coord r cap v k]?=
      lookup row (build r row.entries.keys) r cap k v := by
  cases h : lookup row _ r cap k v with
  | none =>
    apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
    rw [← Bool.not_eq_true,List.contains_iff_mem]
    intro hm
    obtain ⟨⟨j,x⟩,hmem,eq⟩ := List.mem_map.mp hm
    change j=coord r cap v k at eq
    subst j
    have present := (entry_spec row r cap hk x).mp hmem
    rw [h] at present
    contradiction
  | some x =>
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) (distinct row r cap)
      ((entry_spec row r cap hk x).mpr h)

theorem cells_bound : (secondary row r cap).entries.keys.length≤row.entries.keys.length := by
  have first : (secondary row r cap).entries.keys.length≤(entries row r cap).length := by
    simpa only [secondary,Std.TreeMap.length_keys] using
      (Std.TreeMap.size_ofList_le (l:=entries row r cap) (cmp:=compare))
  exact first.trans (List.length_filterMap_le ..)


private theorem coord_range (rp : 0<r) (v : ℤ) {k : ℕ} (hk : k<cap) :
    0≤coord r cap v k ∧ coord r cap v k<((r*cap:ℕ):ℤ) := by
  have rp : (0:ℤ)<r := by exact_mod_cast rp
  have lo := Int.emod_nonneg v rp.ne'
  have high := Int.emod_lt_of_pos v rp
  have step : v%(r:ℤ)+1≤r := by omega
  have bound := mul_le_mul_of_nonneg_right step (show (0:ℤ)≤cap by positivity)
  have hc : (k:ℤ)<cap := by exact_mod_cast hk
  unfold coord
  push_cast
  constructor
  · exact add_nonneg (mul_nonneg lo (by positivity)) (by positivity)
  · nlinarith only [bound,hc]

theorem secondary_range (rp : 0<r) (v : ℤ) (x : Mask)
    (h : (secondary row r cap).entries[v]?=some x) :
    0≤v ∧ v≤((r*cap-1:ℕ):ℤ) := by
  have ha := Std.TreeMap.mem_ofList.mp ((Std.TreeMap.getElem?_eq_some_iff.mp h).1)
  rw [List.contains_iff_mem] at ha
  obtain ⟨⟨j,o⟩,hm,hj⟩ := List.mem_map.mp ha
  obtain ⟨u,hu,dep⟩ := List.mem_filterMap.mp hm
  obtain ⟨small,_,key⟩ := deposit_spec row r cap dep
  have ran := coord_range r cap rp u ((idx_in_bounds row r hu).trans_le small)
  change j=v at hj
  rw [← hj]
  change j=coord r cap u ((bucketAt row r u).toList.idxOf u) at key
  rw [key]
  omega

/-- A stored secondary payload always comes from a retained primary row. -/
theorem source_payload (v : ℤ) (x : Mask) (hit : (secondary row r cap).entries[v]?=some x) :
    ∃ k : ℤ, row.entries[k]?=some x := by
  have ha := Std.TreeMap.mem_ofList.mp ((Std.TreeMap.getElem?_eq_some_iff.mp hit).1)
  rw [List.contains_iff_mem] at ha
  obtain ⟨⟨j,y⟩,seen,eq⟩ := List.mem_map.mp ha
  change j=v at eq
  subst j
  have value : (secondary row r cap).entries[v]?=some y :=
    Std.TreeMap.getElem?_ofList_of_mem (by simp) (distinct row r cap) seen
  have xy := Option.some.inj (hit.symm.trans value)
  subst y
  obtain ⟨k,_,entered⟩ := List.mem_filterMap.mp seen
  exact ⟨k,(deposit_spec row r cap entered).2.1⟩

open TableWordProgram SignedWordProgram

private def coordTail {w n : ℕ} (cap : ℕ) (target rank divisor quotient : Fin n) : Program w n (n+5) :=
  .step (.arithmetic (.multiply divisor quotient)) <|
  .step (.arithmetic (.subtract (old target 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.const (SignedWord.encode w cap))) <|
  .step (.arithmetic (.multiply (fresh (n:=n) (k:=3) 1 (by decide))
    (fresh (n:=n) (k:=3) 2 (by decide)))) <|
  .step (.arithmetic (.add (fresh (n:=n) (k:=4) 3 (by decide)) (old rank 4))) <|
  .done _

private def coordTailOut {n : ℕ} : Fin (n+5) := fresh 4 (by decide)

private theorem coordTail_correct {w n : ℕ} (cap : ℕ) (target rank divisor quotient : Fin n)
    (values : Fin n → BitVec w) (v : ℤ) (r k : ℕ)
    (hv : values target=SignedWord.encode w v) (hk : values rank=SignedWord.encode w k)
    (hr : values divisor=SignedWord.encode w r) (hq : values quotient=SignedWord.encode w (v/(r:ℤ))) :
    (coordTail cap target rank divisor quotient).eval values coordTailOut =
      SignedWord.encode w (coord r cap v k) := by
  simp only [coordTail,coordTailOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_old (n:=n) (k:=3),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=2),snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),
    old_zero,Nat.reduceLT,↓reduceDIte,hv,hk,hr,hq]
  rw [SignedWord.encode_mul,SignedWord.encode_sub,SignedWord.encode_mul,SignedWord.encode_add]
  unfold coord
  congr 1
  have h := Int.emod_add_mul_ediv v (r:ℤ)
  exact congrArg (fun x : ℤ => x*(cap:ℤ)+k) (by linarith only [h])

private def modulusWord (w n r : ℕ) : Program w n (n+1) :=
  .single (.arithmetic (.const (BitVec.ofNat w r)))

private def quotientWord {w n : ℕ} (target : Fin n) : Program w (n+1) ((n+1)+11) :=
  arithmetic (floorCode (old target 1) (Fin.last n))

/-- The arithmetic prefix for the secondary lookup handles negative
differences by the same compiled Euclidean division as the signed key model. -/
def coordCode {w n : ℕ} (r cap : ℕ) (target rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let div := quotientWord (w:=w) target
  let pre := (modulusWord w n r).append div
  let finish := coordTail cap (Fin.castLE pre.le target) (Fin.castLE pre.le rank)
    (Fin.castLE div.le (Fin.last n)) (Fin.last ((n+1)+10))
  ⟨((n+1)+11)+5,pre.append finish,coordTailOut⟩

theorem coordCode_value {w n : ℕ} (r cap : ℕ) (target rank : Fin n) (values : Fin n → BitVec w)
    (v : ℤ) (k : ℕ) (wpos : 0<w) (rp : 0<r) (rw : r<2^w) (fit : SignedWord.Fits w v)
    (hv : values target=SignedWord.encode w v) (hk : values rank=BitVec.ofNat w k) :
    (coordCode r cap target rank).code.eval values (coordCode r cap target rank).result =
      SignedWord.encode w (coord r cap v k) := by
  let m := modulusWord w n r
  let div := quotientWord (w:=w) target
  let pre := m.append div
  let vals := pre.eval values
  have last : m.eval values (Fin.last n)=BitVec.ofNat w r := by
    simp [m,modulusWord,Program.single,Program.eval,Op.eval,PESS.WordArithmeticProgram.Op.eval]
  have tmp : m.eval values (old target 1)=SignedWord.encode w v :=
    (m.eval_prefix values target).trans hv
  have q : vals (Fin.last ((n+1)+10))=SignedWord.encode w (v/(r:ℤ)) := by
    dsimp only [vals,pre,div,quotientWord]
    rw [Program.eval_append,TableWordProgram.arithmetic_eval,floorCode_value wpos,tmp,last]
    exact SignedWord.floorDivide_encode wpos fit r rp rw
  have vval : vals (Fin.castLE pre.le target)=SignedWord.encode w v := (pre.eval_prefix values target).trans hv
  have kval : vals (Fin.castLE pre.le rank)=SignedWord.encode w k := by
    change pre.eval values (Fin.castLE pre.le rank)=_
    rw [pre.eval_prefix,hk]
    simp [SignedWord.encode]
  have divisor : vals (Fin.castLE div.le (Fin.last n))=SignedWord.encode w r := by
    rw [show vals (Fin.castLE div.le (Fin.last n))=m.eval values (Fin.last n) by
      exact div.eval_prefix (m.eval values) (Fin.last n),last]
    simp [SignedWord.encode]
  simp only [coordCode,Program.eval_append]
  exact coordTail_correct cap _ _ _ _ vals v r k vval kval divisor q


open QRACMConcretePivotRows QRACMConcretePivotWord

def readCode {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ)
    (slot target rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let step := coordCode (w:=w) r cap target rank
  let next := rowCode (r*cap-1) (fun i => secondary (rows i) r cap)
    (Fin.castLE step.code.le slot) step.result
  ⟨next.out,step.code.append next.code,next.result⟩

/-- Coherent secondary lookup with array construction directly from the
ordered secondary rows. -/
def capturedReadCode {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ)
    (slot target rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let step := coordCode (w:=w) r cap target rank
  let next := QRACMConcreteOrderedCapture.code (r*cap-1) (fun i => secondary (rows i) r cap)
    (Fin.castLE step.code.le slot) step.result
  ⟨next.out,step.code.append next.code,next.result⟩

theorem capturedReadCode_eq {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ) (pos : 0<r)
    (slot target rank : Fin n) :
    capturedReadCode (w:=w) rows r cap slot target rank=readCode (w:=w) rows r cap slot target rank := by
  let step := coordCode (w:=w) r cap target rank
  have same := QRACMConcreteOrderedCapture.code_eq (w:=w) (r*cap-1) (fun i => secondary (rows i) r cap)
    (fun i => secondary_range (rows i) r cap pos) (Fin.castLE step.code.le slot) step.result
  exact congrArg (fun next : SignedKeyWordProgram.Code w step.out =>
    (⟨next.out,step.code.append next.code,next.result⟩ : SignedKeyWordProgram.Code w n)) same

/-- Apply the sparse row program after coherent second-prime address
calculation. This is the exact original checked second-prime pivot lookup. -/
theorem readCode_correct {t w n : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ)
    (slot target rank : Fin n) (values : Fin n → BitVec w)
    (i : Fin t) (v : ℤ) (k : ℕ) (hk : k<cap) (vf : SignedWord.Fits w v)
    (wide : 1<w) (rp : 0<r) (rf : r<2^w)
    (keyBound : (t:ℤ)*(((r*cap-1:ℕ):ℤ)+1)≤(2:ℤ)^(w-1))
    (records : (QRACMConcretePivotRows.index (r*cap-1) (fun j => secondary (rows j) r cap)).entries.keys.length+1<2^w)
    (hslot : values slot=BitVec.ofNat w i.val) (hv : values target=SignedWord.encode w v)
    (hr : values rank=BitVec.ofNat w k) :
    let D := readCode (w:=w) rows r cap slot target rank
    D.code.eval values D.result=BitVec.ofNat w
      (packed (lookup (rows i) (build r (rows i).entries.keys) r cap k v)) := by
  let step := coordCode (w:=w) r cap target rank
  let vals := step.code.eval values
  have coordOk : vals step.result=SignedWord.encode w (coord r cap v k) :=
    coordCode_value r cap target rank values v k (by omega) rp rf vf hv hr
  have slotOk : vals (Fin.castLE step.code.le slot)=BitVec.ofNat w i.val :=
    (step.code.eval_prefix values slot).trans hslot
  have hrange := coord_range r cap rp v hk
  have positive : (0:ℤ)<t := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have bound : ((r*cap:ℕ):ℤ)≤2^(w-1) := by
    have capPos : 0<cap := Nat.zero_lt_of_lt hk
    have decom := Nat.sub_add_cancel (Nat.mul_pos rp capPos)
    have keyPos : ((r*cap:ℕ):ℤ)=((r*cap-1:ℕ):ℤ)+1 := by exact_mod_cast decom.symm
    rw [← keyPos] at keyBound
    exact (le_mul_of_one_le_left (by positivity) (by omega : (1:ℤ)≤t)).trans keyBound
  have fits : SignedWord.Fits w (coord r cap v k) :=
    ⟨(neg_nonpos.mpr (by positivity)).trans hrange.1,hrange.2.trans_le bound⟩
  have h := rowCode_correct (r*cap-1) (fun j => secondary (rows j) r cap)
    (Fin.castLE step.code.le slot) step.result vals (fun j => secondary_range (rows j) r cap rp)
    i (coord r cap v k) fits wide keyBound records slotOk coordOk
  rw [lookup_eq (rows i) r cap v k hk] at h
  simpa only [readCode,Program.eval_append,step,vals] using h

theorem packed_cells_bound {t S : ℕ} (rows : Fin t → ExactIndex) (r cap : ℕ)
    (sized : ∀ i, (rows i).entries.keys.length≤S) :
    (QRACMConcretePivotRows.index (r*cap-1) (fun i => secondary (rows i) r cap)).entries.keys.length≤t*S :=
  QRACMConcretePivotRows.cells_bound _ _ _ (fun i => (cells_bound (rows i) r cap).trans (sized i))

end
end PESS.QRACMConcreteSecondaryRows
