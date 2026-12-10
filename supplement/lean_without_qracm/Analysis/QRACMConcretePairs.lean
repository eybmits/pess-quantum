import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Disjoint fixed collision pairs exist in number at least half the
surplus, independently of any table, decoder or sampled residue. -/
namespace PESS.QRACMConcretePairs

open scoped BigOperators

noncomputable section

variable {X : Type*} [Fintype X] (key : X → ℤ)

private abbrev Value := Finset.univ.image key
private abbrev Fiber (v : Value key) := {x : X // key x=v.val}

private def partition : X ≃ (Σ v : Value key,Fiber key v) where
  toFun x := ⟨⟨key x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩,⟨x,rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨v,hv⟩,⟨x,hx⟩⟩
    change key x=v at hx
    subst v
    rfl

private abbrev Half (v : Value key) := Fin (Fintype.card (Fiber key v)/2)
private abbrev Pairs := Σ v : Value key, Half key v

private def first (p : Pairs key) : Fiber key p.1 :=
  (Fintype.equivFin (Fiber key p.1)).symm ⟨2*p.2.val,by have := p.2.isLt; omega⟩

private def second (p : Pairs key) : Fiber key p.1 :=
  (Fintype.equivFin (Fiber key p.1)).symm ⟨2*p.2.val+1,by have := p.2.isLt; omega⟩

private theorem first_injective : Function.Injective (fun p : Pairs key => (first key p).val) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  have hw : v=w := by
    apply Subtype.ext
    have e := congrArg key he
    rwa [(first key ⟨v,i⟩).property,(first key ⟨w,j⟩).property] at e
  subst w
  have hf : first key ⟨v,i⟩=first key ⟨v,j⟩ := Subtype.ext he
  have h := (Fintype.equivFin (Fiber key v)).symm.injective hf
  have n := congrArg Fin.val h
  change 2*i.val=2*j.val at n
  have hEq : i=j := Fin.ext (by omega)
  subst j
  rfl

private theorem second_injective : Function.Injective (fun p : Pairs key => (second key p).val) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  have hw : v=w := by
    apply Subtype.ext
    have e := congrArg key he
    rwa [(second key ⟨v,i⟩).property,(second key ⟨w,j⟩).property] at e
  subst w
  have hf : second key ⟨v,i⟩=second key ⟨v,j⟩ := Subtype.ext he
  have h := (Fintype.equivFin (Fiber key v)).symm.injective hf
  have n := congrArg Fin.val h
  change 2*i.val+1=2*j.val+1 at n
  have hEq : i=j := Fin.ext (by omega)
  subst j
  rfl

private theorem disjoint (p q : Pairs key) : (first key p).val≠(second key q).val := by
  rcases p with ⟨v,i⟩
  rcases q with ⟨w,j⟩
  intro he
  have hw : v=w := by
    apply Subtype.ext
    have e := congrArg key he
    rwa [(first key ⟨v,i⟩).property,(second key ⟨w,j⟩).property] at e
  subst w
  have hf : first key ⟨v,i⟩=second key ⟨v,j⟩ := Subtype.ext he
  have h := (Fintype.equivFin (Fiber key v)).symm.injective hf
  have n := congrArg Fin.val h
  change 2*i.val=2*j.val+1 at n
  omega

private theorem count :
    Fintype.card X - (Finset.univ.image key).card ≤ 2*Fintype.card (Pairs key) := by
  have total := Fintype.card_congr (partition key)
  rw [Fintype.card_sigma] at total
  have bounds : (∑ v : Value key, Fintype.card (Fiber key v)) ≤
      ∑ v : Value key, (1+2*(Fintype.card (Fiber key v)/2)) := by
    apply Finset.sum_le_sum
    intro v _
    omega
  have targets : (∑ _v : Value key,(1:ℕ))=(Finset.univ.image key).card := by
    simp
  have pairs : Fintype.card (Pairs key) = ∑ v : Value key, Fintype.card (Fiber key v)/2 := by
    rw [Fintype.card_sigma]
    simp only [Half,Fintype.card_fin]
  rw [Finset.sum_add_distrib,targets,←Finset.mul_sum,←pairs,←total] at bounds
  omega

/-- At least half the surplus can be packed into globally disjoint pairs. -/
theorem enough :
    ∃ (D : ℕ) (left right : Fin D → X),
      Fintype.card X-(Finset.univ.image key).card≤2*D ∧
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i j, left i≠right j) ∧ (∀ i, key (left i)=key (right i)) := by
  let D := Fintype.card (Pairs key)
  let e := (Fintype.equivFin (Pairs key)).symm
  let left (i : Fin D) := (first key (e i)).val
  let right (i : Fin D) := (second key (e i)).val
  exact ⟨D,left,right,count key,(first_injective key).comp e.injective,
    (second_injective key).comp e.injective,fun i j => disjoint key (e i) (e j),
    fun i => (first key (e i)).property.trans (second key (e i)).property.symm⟩

end
end PESS.QRACMConcretePairs
