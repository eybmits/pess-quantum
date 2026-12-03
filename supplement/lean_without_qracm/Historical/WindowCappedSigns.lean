import PESS.CompactBoxSplit
import Mathlib.Data.ZMod.Basic

/-! Force a positive coordinate and encode all other signs by ternary digits.
This removes the trivial zero solution with at most one search per original
coordinate. It remains valid for arbitrary modular weights. -/
namespace PESS.WindowCappedSigns
open CarryCore CompactBoxSplit
open scoped BigOperators
variable {m q : ℕ}

def radix (k j : Fin m) : ℕ := if j=k then 1 else 3
theorem positive (k j : Fin m) : 1 ≤ radix k j := by unfold radix; split <;> decide

def total (a : Fin m → ZMod q) (bits : Finset (Fin m)) := ∑ j, if j∈bits then a j else 0
def target (a : Fin m → ZMod q) (k : Fin m) := (∑ j, if j=k then 0 else a j)-a k

def pos (k : Fin m) (x : DigitBox (radix k)) := Finset.univ.filter (fun j => j=k ∨ x.val j=2)
def neg (k : Fin m) (x : DigitBox (radix k)) := Finset.univ.filter (fun j => j≠k ∧ x.val j=0)

theorem decode (a : Fin m → ZMod q) (k : Fin m) (x : DigitBox (radix k))
    (found : value a x.val=target a k) :
    pos k x≠neg k x ∧ total a (pos k x)=total a (neg k x) := by
  constructor
  · intro eq
    have belongs : k∈pos k x := by simp [pos]
    have no : k∉neg k x := by simp [neg]
    exact no (eq ▸ belongs)
  · have coord (j : Fin m) :
        x.val j • a j+(if j∈neg k x then a j else 0)+(if j=k then a j else 0) =
        (if j=k then 0 else a j)+(if j∈pos k x then a j else 0) := by
      by_cases e : j=k
      · subst j
        have hw : x.val k < 1 := by simpa [radix] using x.property k
        simp [pos,neg,show x.val k=0 by omega]
      · have hw : x.val j<3 := by simpa [radix,e] using x.property j
        rcases show x.val j=0 ∨ x.val j=1 ∨ x.val j=2 by omega with h|h|h <;>
          simp [pos,neg,e,h,two_mul]
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => coord j)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
    change value a x.val +total a (neg k x)+a k =
      (∑ j, if j=k then 0 else a j)+total a (pos k x) at H
    rw [found] at H
    unfold target at H
    linear_combination -H

def encode (k : Fin m) (A B : Finset (Fin m)) : DigitBox (radix k) :=
  ⟨fun j => if j=k then 0 else if j∈A then (if j∈B then 1 else 2) else (if j∈B then 0 else 1),by
    intro j; dsimp only [radix]; split_ifs <;> decide⟩

theorem encode_hits (a : Fin m → ZMod q) (k : Fin m) (A B : Finset (Fin m))
    (hk : k∈A) (notB : k∉B) (eq : total a A=total a B) :
    value a (encode k A B).val=target a k := by
  have coord (j : Fin m) :
      ((encode k A B).val j) • a j+(if j∈B then a j else 0)+(if j=k then a j else 0) =
        (if j=k then 0 else a j)+(if j∈A then a j else 0) := by
    by_cases atK : j=k
    · subst j; simp [encode,hk,notB]
    · by_cases left : j∈A <;> by_cases right : j∈B <;> simp [encode,atK,left,right,two_mul]
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => coord j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  change value a (encode k A B).val +total a B+a k =
    (∑ j, if j=k then 0 else a j)+total a A at H
  rw [eq] at H
  unfold target
  linear_combination H

theorem forced_iff (a : Fin m → ZMod q) :
    (∃ A B : Finset (Fin m), A≠B ∧ total a A=total a B) ↔
      ∃k, ∃ x : DigitBox (radix k), value a x.val=target a k := by
  constructor
  · rintro ⟨A,B,ne,eq⟩
    have separate : ∃k, ¬(k∈A ↔ k∈B) := by
      by_contra! h
      exact ne (Finset.ext h)
    obtain ⟨k,h⟩ := separate
    by_cases hk : k∈A
    · have no : k∉B := fun hb => h ⟨fun _ => hb,fun _ => hk⟩
      exact ⟨k,encode k A B,encode_hits a k A B hk no eq⟩
    · have yes : k∈B := by by_contra no; exact h ⟨fun x => (hk x).elim,fun x => (no x).elim⟩
      exact ⟨k,encode k B A,encode_hits a k B A yes hk eq.symm⟩
  · rintro ⟨k,x,h⟩
    exact ⟨_,_,decode a k x h⟩

end PESS.WindowCappedSigns
