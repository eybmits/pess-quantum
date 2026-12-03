import Historical.IntegerCandidateLayout

/-! Recover one original mask from a measured live-coordinate mask. Each
descriptor coordinate scans only the live coordinate list. The coordinate
transport and family lift use the counted upstream algorithms. -/
namespace PESS.IntegerCandidateWork
open IntegerHeadlineStructure IntegerHeadlineCore IntegerVisibleFamily IntegerKey IntegerPermutation
open CoreFamilyUniform CoreProductEncoding ClassicalDescriptionTransport ClassicalFamilyRecovery
open CarryCore

def rankIn {A : Type} [DecidableEq A] (x : A) : List A → ℕ × ℕ
  | [] => (0,1)
  | y::ys => if y=x then (0,1) else
      let r := rankIn x ys
      (r.1+1,r.2+1)

theorem rankIn_spec {A : Type} [DecidableEq A] (x : A) (ls : List A) :
    (rankIn x ls).1 = ls.idxOf x ∧ (rankIn x ls).2 ≤ ls.length+1 := by
  induction ls with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y ys ih =>
    by_cases he : y=x
    · simp [rankIn,he]
    · simp only [rankIn,ite_eq_right he,List.idxOf_cons_ne _ he,ih.1,List.length_cons]
      exact ⟨trivial,Nat.add_le_add_right ih.2 1⟩

def pick {m : ℕ} (mask : Fin m → Bool) : Finset (Fin m) := Finset.univ.filter (fun i => mask i)

def readDigit {m k : ℕ} (L : Layout m) (bits : Fin k → Bool) (j : Fin m) : ℕ × ℕ :=
  let pos := rankIn j L.live.toList
  let out := if hi : pos.1<k then
     if L.weight j<0 then !(bits ⟨pos.1,hi⟩) else bits ⟨pos.1,hi⟩
    else false
  (if out then 1 else 0,pos.2+L.live.size+7)

private theorem live_rank {m : ℕ} (d : Fin m → ℕ) (i : Fin (Fintype.card (Live d))) :
    (List.ofFn (fun k => (order d k).val)).idxOf (order d i).val = i.val := by
  let f (k : Fin (Fintype.card (Live d))) := (order d k).val
  have h : StrictMono f := fun _ _ p => (order d).strictMono p
  let z : Fin (List.ofFn f).length := ⟨i.val,by simp⟩
  have hr := List.get_idxOf h.sortedLT_ofFn.nodup z
  simpa [List.get_eq_getElem,f,z] using hr

private theorem read_live {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (mask : Fin (signedCore b p t ht).dimension → Bool)
    (i : Fin (signedCore b p t ht).dimension) :
    (readDigit (prepare b p t) mask (order (descriptor b p t).radix i).val).1 =
      if i∈flip (signedCore b p t ht).weight (pick mask) then 1 else 0 := by
  have w : (descriptor b p t).weight (order (descriptor b p t).radix i).val =
    (signedCore b p t ht).weight i := rfl
  simp only [readDigit,(rankIn_spec ..).1,layout_live,live_rank (descriptor b p t).radix i,dite_eq_left i.isLt,layout_weight,w]
  by_cases hn : (signedCore b p t ht).weight i<0 <;> cases he : mask i <;> simp [hn,he,IntegerHeadlineCore.flip,pick]

private theorem read_fixed {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (mask : Fin (signedCore b p t ht).dimension → Bool) (j : Fin (descriptor b p t).dimension)
    (fixed : (descriptor b p t).radix j≠2) : (readDigit (prepare b p t) mask j).1=0 := by
  have miss : j ∉ List.ofFn (fun i => (order (descriptor b p t).radix i).val) := by
    intro hin
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hin
    exact fixed (order (descriptor b p t).radix i).property
  simp only [readDigit,(rankIn_spec ..).1,layout_live,List.idxOf_of_notMem miss,List.length_ofFn]
  rw [dite_eq_right (show ¬Fintype.card (Live (descriptor b p t).radix)<(signedCore b p t ht).dimension from lt_irrefl _)]
  rfl

def rawDigits {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (mask : Fin (signedCore b p t ht).dimension → Bool) :
    DigitBox (descriptor b p t).radix :=
  ⟨fun j => (readDigit (prepare b p t) mask j).1,by
    intro j
    change (readDigit (prepare b p t) mask j).1 < _
    by_cases hj : (descriptor b p t).radix j=2
    · obtain ⟨i,hi⟩ := (order (descriptor b p t).radix).surjective ⟨j,hj⟩
      have eq : ((order (descriptor b p t).radix) i).val=j := congrArg Subtype.val hi
      rw [←eq,read_live b p t ht mask i,eq,hj]
      split <;> decide
    · rw [read_fixed b p t ht mask j hj]
      exact (descriptor b p t).positive j⟩

private theorem raw_decodes {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (mask : Fin (signedCore b p t ht).dimension → Bool) :
    let D := descriptor b p t
    let c := signedCore b p t ht
    c.encode (D.encode.symm (rawDigits b p t ht mask)) = flip c.weight (pick mask) := by
  dsimp only
  let D := descriptor b p t
  let d := rawDigits b p t ht mask
  let e := order D.radix
  apply Finset.ext
  intro i
  change i ∈ (Finset.univ.filter (fun j : Live D.radix => (D.encode (D.encode.symm d)).val j.val=1)).map
    e.symm.toEquiv.toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,hi⟩ := Finset.mem_map.mp h
    have h := (Finset.mem_filter.mp hj).2
    have hi' : e.symm j=i := hi
    have eq := e.symm_apply_eq.mp hi'
    subst j
    rw [Equiv.apply_symm_apply] at h
    change (readDigit (prepare b p t) mask (e i).val).1=1 at h
    rw [read_live b p t ht mask i] at h
    split at h <;> simp_all
  · intro hi
    apply Finset.mem_map.mpr
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.symm_apply_apply i⟩
    rw [Equiv.apply_symm_apply]
    change (readDigit (prepare b p t) mask (e i).val).1=1
    rw [read_live b p t ht mask i,ite_eq_left hi]

/-- Materialize every original descriptor digit exactly once. The output
coordinate function reads the resulting array during the counted family lift. -/
def materialize {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (L : Layout (descriptor b p t).dimension) (hL : L=prepare b p t)
    (mask : Fin (signedCore b p t ht).dimension → Bool) : DigitBox (descriptor b p t).radix × ℕ :=
  let data := Array.ofFn fun j => readDigit L mask j
  let atJ (j : Fin (descriptor b p t).dimension) := data[j.val]'(by simp [data])
  let box : DigitBox (descriptor b p t).radix := ⟨fun j => (atJ j).1,by
    intro j
    have h : (readDigit (prepare b p t) mask j).1 < (descriptor b p t).radix j :=
      (rawDigits b p t ht mask).property j
    simpa only [atJ,data,Array.getElem_ofFn,hL,Fin.eta] using h⟩
  (box,(∑ j, ((atJ j).2+2))+3)

theorem materialize_value {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (L : Layout (descriptor b p t).dimension) (hL : L=prepare b p t)
    (mask : Fin (signedCore b p t ht).dimension → Bool) :
    (materialize b p t ht L hL mask).1=rawDigits b p t ht mask := by
  apply Subtype.ext
  funext j
  simp only [materialize,Array.getElem_ofFn,hL,rawDigits]

theorem materialize_work {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p) (ht : t∈tags p)
    (L : Layout (descriptor b p t).dimension) (hL : L=prepare b p t)
    (mask : Fin (signedCore b p t ht).dimension → Bool) :
    (materialize b p t ht L hL mask).2 ≤ (n+1)*(2*n+12)+3 := by
  have limit : L.live.toList.length ≤ n+1 := by
    rw [hL,layout_live,List.length_ofFn]
    exact (signedCore b p t ht).dimension_le
  have size : L.live.size ≤ n+1 := by simpa using limit
  have cnt (j : Fin (descriptor b p t).dimension) : (readDigit L mask j).2+2 ≤ 2*n+12 := by
    have h := (rankIn_spec j L.live.toList).2
    dsimp only [readDigit]; omega
  have sums := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cnt j)).trans_eq
    (by simp : (∑ _ : Fin (descriptor b p t).dimension,(2*n+12))=(descriptor b p t).dimension*(2*n+12))
  have hd := family_dimension (two n) b (fun _ => Nat.le_succ 1) p t
  simp only [materialize,Array.getElem_ofFn]
  exact Nat.add_le_add_right (sums.trans (Nat.mul_le_mul_right _ hd)) _

/-- The mask is indexed by the compact coordinates; perm is a read of the
already materialized sorting permutation. -/
def recover {n : ℕ} (b : Fin n → ℕ) (perm : Fin n → Fin n) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) (mask : Fin (signedCore b p t ht).dimension → Bool) : List (Fin n) × ℕ :=
  let L := prepare b p t
  let raw := materialize b p t ht L rfl mask
  let decoded := familyDecode (two n) b (fun _ => Nat.le_succ 1) p t raw.1
  let lifted := liftRun (two n) (fun _ => le_rfl) p t ht decoded.value
  let out := ((List.finRange n).filter (fun i => lifted.value.val i=1)).map perm
  (out,L.work+raw.2+decoded.cost+lifted.cost+5*n+4)

theorem recover_value {n : ℕ} (a : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) (mask : Fin (candidate a p t ht).m → Bool) :
    ((recover (weights (sorted a) n) (Tuple.sort a) p t ht mask).1).toFinset =
      (candidate a p t ht).decode (pick mask) := by
  let b := weights (sorted a) n
  let core := signedCore b p t ht
  let D := descriptor b p t
  let x := D.encode.symm (rawDigits b p t ht mask)
  have H := raw_decodes b p t ht mask
  have id_x : x = (core.encode.trans (flipEquiv core.weight)).symm (pick mask) := by
    apply core.encode.injective
    rw [Equiv.symm_trans_apply,Equiv.apply_symm_apply]
    exact H
  have hs : ((recover b (Tuple.sort a) p t ht mask).1).toFinset = originalSubset a p t ht x := by
    ext i
    simp only [recover,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,liftRun_value,familyDecode_value]
    rw [materialize_value b p t ht (prepare b p t) rfl mask]
    change (∃ j, (lift (two n) (fun _ => le_rfl) p t ht x).val j=1 ∧ (Tuple.sort a) j=i) ↔ _
    simp only [originalSubset,IntegerPermutation.back,Finset.mem_map]
    change _ ↔ ∃ j, j ∈ Finset.univ.filter (fun k => (lift (two n) (fun _ => le_rfl) p t ht x).val k=1) ∧ (Tuple.sort a) j=i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact hs.trans (congrArg (originalSubset a p t ht) id_x)

theorem recover_work {n : ℕ} (b : Fin n → ℕ) (perm : Fin n → Fin n) (p : Plan (two n))
    (t : Tag p) (ht : t∈tags p) (mask : Fin (signedCore b p t ht).dimension → Bool) :
    (recover b perm p t ht mask).2 ≤ 41*(n+1)+4+((n+1)*(2*n+12)+3)+(2*n+3)+(14*n+2)+5*n+4 := by
  dsimp only [recover]
  gcongr
  · exact prepare_cost ..
  · apply materialize_work
  · apply familyDecode_cost
  · apply liftRun_cost

end PESS.IntegerCandidateWork
