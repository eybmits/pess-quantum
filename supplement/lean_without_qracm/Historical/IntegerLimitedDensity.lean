import Historical.IntegerLimitedRows

/-! Count all successful padded-target/address pairs in a fixed concrete
dictionary. Counting over all outputs at once allows us to use the known
cap on each stored pivot list, independently of the prime settings. -/
namespace PESS.IntegerLimitedDensity

open PaperBirthday PivotAccess PaperPivotLabels IntegerLimitedRows PESSProof.Integer
  PESSProof.Dictionary CorrectionRank CorrectionAccess CountingEncoding ResidueFamily
  ResidueFamily.Parameters DictionaryWords IntegerLimitedTargets
open scoped BigOperators

noncomputable section
open Classical
set_option maxRecDepth 6000

variable {ws os : List ℕ} (C : Parameters ws os)

private def label (z : C.Settings) (x y : Mask) : Fin C.cap :=
  C.flatPlan.label z (pivotKey (ws++os) (merge (x,y)))

abbrev Index (z : C.Settings) :=
  Σ i : Fin C.labels, Σ u : (row C z.1 i).toFinset,
    (sphere u.val C.d) × (masks os.length).toFinset × Fin C.T

/-- Validity here refers to precisely the canonical version of the actual
residue dictionary. A successful table hit before queries only reduces
how many records the capped algorithm retains. -/
def accepted (z : C.Settings) : Finset (Fin C.cap × Fin C.addressSize) :=
  Finset.univ.filter fun t =>
    ((canonical C.flatPlan (pivotKey (ws++os))).decode z t.1 t.2).isSome

private def rank (z : C.Settings) (i : Fin C.labels) (u x y : Mask) : Option (Fin C.corrections) :=
  let _ := C.modulusNe z.1
  let v := label C z x y
  let B := correctBin C z.1 i v
  if h : ∃ j : Fin C.corrections, j.val < B.size ∧
      decodePrepared B j.val = some (encoded (difference x u) y) then some h.choose else none

private def location (z : C.Settings) : Index C z → Option (Fin C.cap × Fin C.addressSize)
  | ⟨i,u,x,y,k⟩ =>
    (rank C z i u x y).map (fun j => (label C z x y,C.coordinates ((i,j),k)))

private theorem covered (z : C.Settings) (t : Fin C.cap × Fin C.addressSize) (ht : t∈accepted C z) :
    ∃ e : Index C z, location C z e=some t := by
  rcases t with ⟨v,a⟩
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ht).2
  obtain ⟨raw,lab⟩ := (decode_iff ..).mp hit
  change (C.decode z v a).map merge=some x at raw
  obtain ⟨⟨x,y⟩,hd,rfl⟩ := Option.map_eq_some_iff.mp raw
  change label C z x y=v at lab
  subst v
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  obtain ⟨u,member,near,yo,good,unique⟩ := read_witness C z i j k _ (x,y) hd
  refine ⟨⟨i,⟨u,List.mem_toFinset.mpr member⟩,⟨x,near⟩,⟨y,List.mem_toFinset.mpr yo⟩,k⟩,?_⟩
  have hr : rank C z i u x y = some j := by
    unfold rank
    dsimp only
    split
    next existsRank =>
      congr 1
      exact Fin.ext ((unique _ existsRank.choose_spec.1).mp existsRank.choose_spec.2)
    next no =>
      exact False.elim (no ⟨j,good,(unique _ good).mpr rfl⟩)
  change (rank C z i u x y).map _ = _
  rw [hr]
  rfl

private theorem sphere_card (u : Mask) (d : ℕ) : (sphere u d).card=u.length.choose d := by
  unfold sphere
  rw [List.toFinset_card_of_nodup ((masks_nodup _).filter _),←List.countP_eq_length_filter]
  exact (sphere_count u d).trans (binom_eq_choose _ _)

theorem count (z : C.Settings) : (accepted C z).card ≤
    C.labels * pivotCap ws.length C.d C.w * ws.length.choose C.d * 2^os.length * C.T := by
  have decode : Fintype.card (accepted C z) ≤ Fintype.card (Index C z) := by
    let choose (t : accepted C z) := (covered C z t t.property).choose
    apply Fintype.card_le_of_injective choose
    intro a b eq
    apply Subtype.ext
    have e := congrArg (location C z) eq
    exact Option.some.inj (((covered C z a a.property).choose_spec).symm.trans
      (e.trans (covered C z b b.property).choose_spec))
  rw [Fintype.card_coe] at decode
  apply decode.trans
  simp only [Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,sphere_card]
  have eo : (masks os.length).toFinset.card = 2^os.length :=
    (List.toFinset_card_of_nodup (masks_nodup _)).trans (masks_length _)
  rw [eo]
  calc
    _ ≤ ∑ _i : Fin C.labels,
          pivotCap ws.length C.d C.w * (ws.length.choose C.d * (2^os.length * C.T)) := by
      apply Finset.sum_le_sum; intro i _
      have wid (u : (row C z.1 i).toFinset) : u.val.length=ws.length :=
        row_length C z.1 i u (List.mem_toFinset.mp u.property)
      simp only [wid,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (row_count C z.1 i))
    _ = _ := by simp; ring

/-- Each fixed table accepts at most one out of every 2^d target/address
pairs after averaging uniformly over both coordinates. For the concrete
target capacity 4·2^h the bound has an additional factor of four. -/
theorem density (z : C.Settings) :
    2^C.d * (accepted C z).card ≤ 2^ws.length * C.addressSize := by
  have cap := Nat.div_mul_le_self (8*C.w*2^ws.length) (ws.length.choose C.d)
  change pivotCap ws.length C.d C.w * ws.length.choose C.d ≤ 8*C.w*2^ws.length at cap
  calc
    _ ≤ 2^C.d * (C.labels * pivotCap ws.length C.d C.w * ws.length.choose C.d * 2^os.length * C.T) :=
      Nat.mul_le_mul_left _ (count C z)
    _ = (C.labels * 2^C.d * 2^os.length * C.T) *
          (pivotCap ws.length C.d C.w * ws.length.choose C.d) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ cap).trans_eq (by
      change _ = 2^ws.length * ((C.labels*(8*C.w*(2^C.d*2^os.length)))*C.T)
      ring)

end
end PESS.IntegerLimitedDensity
