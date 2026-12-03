import Analysis.IntegerHeadlineStructure
import PESS.CoreProductEncoding
import Mathlib.Data.Fintype.Sort

/-! Binary encoding of the integer headline's actual dense-family candidates. -/
namespace PESS.IntegerHeadlineCore
open scoped BigOperators
open CoreProductEncoding CoreFamilyUniform IntegerHeadlineStructure CarryCore CorePartition

/-- A valid candidate on a binary input uses only unit and binary radices. -/
theorem radix_le_two {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (valid : t∈tags p) :
    ∀ i, (familyDescription (two n) b (fun _ => Nat.le_succ 1) p t).radix i≤2 := by
  have low (i : Fin n) (k : ℕ) (hk : k≤2) (h : Fin n) : lowRadix (two n) i k h≤2 := by
    unfold lowRadix
    split_ifs <;> simp_all [two]
  cases p with
  | full => intro i; exact le_rfl
  | split i s =>
    cases t with
    | internal =>
      have valid' : CoreFamilyConstruction.Tag.internal ∈ CoreFamilyConstruction.tags (two n) i s := valid
      exact low i _ (CoreFamilyConstruction.internal_width_valid _ i s
        ((CoreFamilyConstruction.internal_mem _ _ _).mp valid'))
    | carry j =>
      intro h
      change Fin.snoc (α := fun _ : Fin (n+1) => ℕ) (lowRadix (two n) i s.s) 2 h≤2
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simp
      · simpa using low i _ (scale_sizes s).2.2.2 j

private abbrev Live {m : ℕ} (d : Fin m → ℕ) := {i : Fin m // d i=2}

/-- Remove fixed zero digits; every free choice is one live binary coordinate. -/
private def liveSet {m : ℕ} (d : Fin m → ℕ) (x : DigitBox d) : Finset (Live d) :=
  Finset.univ.filter (fun j => x.val j.val=1)

private def fromLive {m : ℕ} (d : Fin m → ℕ) (pos : ∀i,1≤d i)
    (s : Finset (Live d)) : DigitBox d :=
  ⟨fun i => if hi : d i=2 then if (⟨i,hi⟩ : Live d)∈s then 1 else 0 else 0, by
    intro i
    dsimp only
    split_ifs with hi hmem <;> first | omega | exact pos i⟩

private def liveEquiv {m : ℕ} (d : Fin m → ℕ) (low : ∀i,1≤d i) (high : ∀i,d i≤2) :
    DigitBox d ≃ Finset (Live d) where
  toFun := liveSet d
  invFun := fromLive d low
  left_inv x := by
    apply Subtype.ext
    funext i
    have hx := x.property i
    have hi := high i
    by_cases he : d i=2
    · by_cases hv : x.val i=1
      · simp [fromLive,liveSet,he,hv]
      · have hz : x.val i=0 := by omega
        simp [fromLive,liveSet,he,hz]
    · have hz : x.val i=0 := by omega
      simp [fromLive,he,hz]
  right_inv s := by
    ext i
    by_cases h : i∈s <;> simp [liveSet,fromLive,i.property,h]

private theorem live_value {m : ℕ} (d : Fin m → ℕ) (high : ∀i,d i≤2)
    (w : Fin m → ℤ) (x : DigitBox d) :
    (∑j ∈ liveSet d x, w j.val) = weightedSum w x.val := by
  classical
  let f (i : Fin m) : ℤ := w i * (x.val i : ℤ)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => d i=2) f
  have hzero : ∑ j : {i : Fin m // ¬d i=2}, f j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.property
    have hx := x.property j.val
    have hi := high j.val
    have hz : x.val j.val=0 := by omega
    simp [f,hz]
  rw [hzero,add_zero] at hsplit
  rw [show weightedSum w x.val = ∑i, f i from rfl, ←hsplit]
  rw [liveSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hx := x.property i.val
  have hi := i.property
  by_cases hv : x.val i.val=1
  · simp [f,hv]
  · have hz : x.val i.val=0 := by omega
    simp [f,hz]

/-- Every retained dense-family key is a genuine signed subset sum on m free
binary positions. Its population is exactly 2^m, including unit-radix digits. -/
structure SignedCore {X : Type} (n : ℕ) (key : X → ℤ) where
  dimension : ℕ
  dimension_le : dimension ≤ n+1
  weight : Fin dimension → ℤ
  encode : X ≃ Finset (Fin dimension)
  preserves : ∀ x, (∑i ∈ encode x, weight i) = key x

/-- Coordinates are numbered in their natural increasing order, readable from the
list of live radices. This construction applies equally to every scheduled tag. -/
def signedCore {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) : SignedCore n (key (two n) b p t) := by
  let desc := familyDescription (two n) b (fun _ => Nat.le_succ 1) p t
  have hD : desc.dimension≤n+1 := by
    cases p with
    | full => exact Nat.le_succ _
    | split i s => cases t with
      | internal => exact Nat.le_succ _
      | carry j => exact le_rfl
  let L := Live desc.radix
  let m := Fintype.card L
  let rename := (monoEquivOfFin L rfl).symm.toEquiv
  let ee := (liveEquiv desc.radix desc.positive (radix_le_two b p t ht))
  let e := (desc.encode.trans ee).trans (Equiv.finsetCongr rename)
  let w (i : Fin m) := desc.weight (rename.symm i).val
  have hm : m ≤ desc.dimension := by
    exact (Fintype.card_le_of_injective (fun (j : L) => j.val) Subtype.val_injective).trans_eq (Fintype.card_fin _)
  refine ⟨m,hm.trans hD,w,e,?_⟩
  intro x
  have hc := live_value desc.radix (radix_le_two b p t ht) desc.weight (desc.encode x)
  change (∑ i ∈ (liveSet desc.radix (desc.encode x)).map rename.toEmbedding, w i)=_
  rw [Finset.sum_map]
  simpa [w] using hc.trans (desc.key_eq x)

theorem binary_presentation {n : ℕ} (b : Fin n → ℕ) (p : Plan (two n)) (t : Tag p)
    (ht : t∈tags p) :
    ∃ m≤n+1, ∃ w : Fin m → ℤ, ∃ e : Input p t ≃ Finset (Fin m),
      Fintype.card (Input p t)=2^m ∧
      ∀ x, (∑i ∈ e x, w i)=key (two n) b p t x := by
  let c := signedCore b p t ht
  exact ⟨c.dimension,c.dimension_le,c.weight,c.encode,by simpa using Fintype.card_congr c.encode,c.preserves⟩

open IntegerStructure IntegerKey IntegerPermutation

/-- Complement exactly the negative coordinates. This involution makes all
coefficients nonnegative for the ordinary dictionary lookup. -/
def flip {m : ℕ} (w : Fin m → ℤ) (s : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => if w i<0 then i∉s else i∈s)

def flipEquiv {m : ℕ} (w : Fin m → ℤ) : Finset (Fin m) ≃ Finset (Fin m) :=
  let h : Function.Involutive (flip w) := by
    intro s
    ext i
    by_cases hn : w i<0 <;> simp [flip,hn]
  ⟨flip w,flip w,h,h⟩

theorem flip_shift {m : ℕ} (w : Fin m → ℤ) (s : Finset (Fin m)) :
    (value (fun i => (w i).natAbs) (flip w s) : ℤ) =
      (∑ i ∈ s, w i) + ∑ i, (if w i<0 then -(w i) else 0) := by
  have hsel : ∑ i ∈ s, w i = ∑ i, (if i∈s then w i else 0) := by simp
  rw [hsel, ← Finset.sum_add_distrib]
  simp only [value, Nat.cast_sum, flip, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hneg : w i<0 <;> by_cases hmem : i∈s <;>
    simp_all [abs_of_neg,abs_of_nonneg]

/-- One selected core on the actual sorted instance, in the exact form of a
natural-coefficient subset sum. The excess is measured on the new key itself.
Every collision lifts to distinct original subsets of equal total weight. -/
theorem large_binary_source {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (S : ℕ) (large : (S:ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    ∃ m≤n+1, ∃ w : Fin m → ℕ, ∃ decode : Finset (Fin m) → Finset (Fin n),
      (∀ s t, s≠t → value w s=value w t → decode s≠decode t ∧ value a (decode s)=value a (decode t)) ∧
      let F := totalExcess (value w)
      0<F ∧ (2^m)^2≤64^2*(2*n+1)^2*2^n*F ∧
      (2^m)^2*S^2≤64^2*(2*n+1)^4*2^n*F^2 := by
  classical
  let b := weights (sorted a) n
  obtain ⟨p,_,_,_,lift,t,ht,pos,first,second⟩ := large_from_original a promise S large
  obtain ⟨m,hm,w,e,pop,he⟩ := binary_presentation b p t ht
  let v (i : Fin m) := (w i).natAbs
  let enc := e.trans (flipEquiv w)
  let shift : ℤ := ∑ i, if w i<0 then -w i else 0
  let transKey (z : ℤ) := z+shift
  have commute (x : Input p t) : (value v (enc x):ℤ)=transKey (key (two n) b p t x) := by
    change (value v (flip w (e x)):ℤ)=_+shift
    rw [flip_shift,he]
  have image := excess_image_of_commuting (f:=key (two n) b p t)
    (g:=fun y : Finset (Fin m) => (value v y:ℤ)) (φ:=enc) (τ:=transKey) Finset.univ
    enc.injective (fun x y heq => add_right_cancel heq) commute
  rw [Finset.image_univ_of_surjective enc.surjective] at image
  have castImage := excess_image_of_commuting (f:=value v)
    (g:=fun y : Finset (Fin m) => (value v y:ℤ)) (φ:=id) (τ:=fun z : ℕ => (z:ℤ))
    Finset.univ Function.injective_id (fun _ _ eq => Int.ofNat_inj.mp eq) (fun _ => rfl)
  rw [Finset.image_id] at castImage
  have hF : totalExcess (key (two n) b p t)=totalExcess (value v) := image.symm.trans castImage
  refine ⟨m,hm,v,fun s => originalSubset a p t ht (enc.symm s),?_,?_⟩
  · intro s t' ne eq
    apply lift t ht _ _ (fun h => ne (enc.symm.injective h))
    have h1 := commute (enc.symm s)
    have h2 := commute (enc.symm t')
    rw [enc.apply_symm_apply,eq] at h1
    rw [enc.apply_symm_apply] at h2
    exact add_right_cancel (h1.symm.trans h2)
  · change 0<(totalExcess (key (two n) b p t):ℤ) at pos
    change (Fintype.card (Input p t):ℤ)^2≤64^2*(2*(n:ℤ)+1)^2*2^n*(totalExcess (key (two n) b p t):ℤ) at first
    change (Fintype.card (Input p t):ℤ)^2*(S:ℤ)^2≤64^2*(2*(n:ℤ)+1)^4*2^n*(totalExcess (key (two n) b p t):ℤ)^2 at second
    rw [hF] at pos first second
    rw [pop] at first second
    exact ⟨by exact_mod_cast pos, by exact_mod_cast first, by exact_mod_cast second⟩

end PESS.IntegerHeadlineCore
