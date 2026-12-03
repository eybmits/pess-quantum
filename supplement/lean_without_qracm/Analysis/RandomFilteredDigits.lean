import Analysis.RandomCentralRates
import Analysis.RandomOriginal
import Mathlib.RingTheory.Coprime.Lemmas

/-! Conditioning the actual positive integer weights on their low-digit filters.
No independence of the filtered sums or the high digits is postulated. -/
namespace PESSAnalysis.RandomFilteredDigits
open Finset
open scoped BigOperators

/-- The positive integer encoded by the zero-based input address. -/
def positive {N : ℕ} (i : Fin N) : ℤ := (i.val:ℤ)+1

def join (I : Type*) (P r : ℕ) : ((I → Fin P) × (I → Fin r)) ≃ (I → Fin (P*r)) :=
  (Equiv.arrowProdEquivProdArrow I _ _).symm.trans (Equiv.piCongrRight (fun _ =>
    ((Equiv.prodComm (Fin P) (Fin r)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm r P))))

/-- The exact bijection uses low digits 1,...,P and high digits 0,...,r−1. -/
theorem positive_join {I : Type*} {P r : ℕ} (l : I → Fin P) (h : I → Fin r) (i : I) :
    positive (join I P r (l,h) i) = positive (l i)+(P:ℤ)*(h i).val := by
  change (((l i).val+P*(h i).val : ℕ) : ℤ)+1 = ((l i).val:ℤ)+1+(P:ℤ)*(h i).val
  push_cast; ring

def dot {I : Type*} [Fintype I] (c a : I → ℤ) : ℤ := ∑ i, c i*a i

structure Masks (I J : Type*) where
  xL : I → ℤ
  yL : I → ℤ
  xR : J → ℤ
  yR : J → ℤ

def Masks.x {I J : Type*} (M : Masks I J) : I ⊕ J → ℤ := Sum.elim M.xL M.xR
def Masks.y {I J : Type*} (M : Masks I J) : I ⊕ J → ℤ := Sum.elim M.yL M.yR
def Masks.diff {I J : Type*} (M : Masks I J) (i : I ⊕ J) : ℤ := M.x i-M.y i

/-- Four residues of the block sums and the two residues of the full sums. -/
def filters {I J : Type*} [Fintype I] [Fintype J] (p q : ℕ) (M : Masks I J) (a : I ⊕ J → ℤ) :=
  ((((dot M.xL (a ∘ Sum.inl) : ZMod p),(dot M.yL (a ∘ Sum.inl) : ZMod p)),
    ((dot M.xR (a ∘ Sum.inr) : ZMod p),(dot M.yR (a ∘ Sum.inr) : ZMod p))),
    ((dot M.x a : ZMod q),(dot M.y a : ZMod q)))

def passes {I J : Type*} [Fintype I] [Fintype J] (p q : ℕ) (M : Masks I J) (a : I ⊕ J → ℤ) : Prop :=
  filters p q M a = (((1,1),(1,1)),(0,0))

private theorem diff_dot {I J : Type*} [Fintype I] [Fintype J] (M : Masks I J) (a : I ⊕ J → ℤ) :
    dot M.diff a = dot M.x a-dot M.y a := by simp [dot,Masks.diff,sub_mul,Finset.sum_sub_distrib]

private theorem split_dot {I J : Type*} [Fintype I] [Fintype J] (x : I → ℤ) (y : J → ℤ) (a : I ⊕ J → ℤ) :
    dot (Sum.elim x y) a = dot x (a ∘ Sum.inl)+dot y (a ∘ Sum.inr) := by
  unfold dot; exact Fintype.sum_sum_type _

/-- The literal six congruences force divisibility of the integer difference
by the *product* of the coprime filter moduli. -/
theorem product_dvd_of_passes {I J : Type*} [Fintype I] [Fintype J] {p q : ℕ} (hp : p.Coprime q)
    (M : Masks I J) (a : I ⊕ J → ℤ) (ha : passes p q M a) : ((p*q : ℕ):ℤ) ∣ dot M.diff a := by
  unfold passes filters at ha
  simp only [Prod.mk.injEq] at ha
  rw [Nat.cast_mul,diff_dot]
  apply hp.isCoprime.mul_dvd
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [show dot M.x a = _ from split_dot M.xL M.xR a,show dot M.y a = _ from split_dot M.yL M.yR a]
    push_cast
    rw [ha.1.1.1,ha.1.1.2,ha.1.2.1,ha.1.2.2]; ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,ha.2.1,ha.2.2,sub_self]

private theorem cast_dot_congr {I : Type*} [Fintype I] (p : ℕ) (c a b : I → ℤ)
    (h : ∀ i, (a i : ZMod p)=(b i : ZMod p)) : (dot c a : ZMod p)=(dot c b : ZMod p) := by
  unfold dot; push_cast; simp only [h]

/-- Filtering the full integer input sees only its low digits. -/
theorem filters_join {I J : Type*} [Fintype I] [Fintype J] (p q r : ℕ) (M : Masks I J)
    (l : I ⊕ J → Fin (p*q)) (h : I ⊕ J → Fin r) :
    filters p q M (fun i => positive (join _ (p*q) r (l,h) i)) =
      filters p q M (fun i => positive (l i)) := by
  let a := fun i => positive (join _ (p*q) r (l,h) i)
  let b := fun i => positive (l i)
  have hp (i) : (a i : ZMod p)=(b i : ZMod p) := by dsimp [a,b]; rw [positive_join]; push_cast; simp
  have hq (i) : (a i : ZMod q)=(b i : ZMod q) := by dsimp [a,b]; rw [positive_join]; push_cast; simp
  unfold filters
  exact Prod.ext (Prod.ext (Prod.ext (cast_dot_congr p _ _ _ (fun i => hp (Sum.inl i)))
    (cast_dot_congr p _ _ _ (fun i => hp (Sum.inl i))))
    (Prod.ext (cast_dot_congr p _ _ _ (fun i => hp (Sum.inr i))) (cast_dot_congr p _ _ _ (fun i => hp (Sum.inr i))))) <|
    Prod.ext (cast_dot_congr q _ _ _ hq) (cast_dot_congr q _ _ _ hq)

def shift {I : Type*} [Fintype I] {P : ℕ} (c : I → ℤ) (l : I → Fin P) : ℤ :=
  -(dot c (fun i => positive (l i))/(P:ℤ))

private theorem shift_spec {I : Type*} [Fintype I] {P : ℕ} (c : I → ℤ) (l : I → Fin P)
    (h : (P:ℤ) ∣ dot c (fun i => positive (l i))) :
    (P:ℤ)*shift c l = - dot c (fun i => positive (l i)) := by
  rw [shift,mul_neg,Int.mul_ediv_cancel' h]

theorem equality_iff_high {I J : Type*} [Fintype I] [Fintype J] {p q r : ℕ}
    (hpq : p.Coprime q) (hn : 0<p*q) (M : Masks I J) (l : I ⊕ J → Fin (p*q))
    (h : I ⊕ J → Fin r) (pass : passes p q M (fun i => positive (l i))) :
    dot M.x (fun i => positive (join _ (p*q) r (l,h) i)) = dot M.y (fun i => positive (join _ (p*q) r (l,h) i)) ↔
      RandomInversion.total M.diff h = shift M.diff l := by
  have P0 : ((p*q : ℕ):ℤ)≠0 := by exact_mod_cast hn.ne'
  have eqn : dot M.diff (fun i => positive (join _ (p*q) r (l,h) i)) =
      dot M.diff (fun i => positive (l i)) + ((p*q:ℕ):ℤ)*RandomInversion.total M.diff h := by
    unfold dot RandomInversion.total
    simp_rw [positive_join,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  have target := shift_spec M.diff l (product_dvd_of_passes hpq M _ pass)
  rw [←sub_eq_zero,←diff_dot,eqn]
  constructor
  · intro hh; apply Int.eq_of_mul_eq_mul_left P0; linarith only [hh,target]
  · intro hh; rw [hh,target]; omega

/-- The low-digit carry is uniformly in the integer target range of the LLT. -/
theorem shift_bound {I J : Type*} [Fintype I] [Fintype J] {p q : ℕ} (hpq : p.Coprime q)
    (hn : 0<p*q) (M : Masks I J) (l : I ⊕ J → Fin (p*q))
    (hb : ∀ i, |M.diff i| ≤ 1) (pass : passes p q M (fun i => positive (l i))) :
    |shift M.diff l| ≤ (Fintype.card (I⊕J) : ℤ) := by
  let P : ℤ := ((p*q:ℕ):ℤ)
  have pp : 0 < P := by dsimp only [P]; exact_mod_cast hn
  have low (i) : |positive (l i)| ≤ P := by
    have hi := (l i).isLt
    unfold positive
    rw [abs_of_nonneg (by positivity)]
    dsimp only [P]; omega
  have bound : |dot M.diff (fun i => positive (l i))| ≤ (Fintype.card (I⊕J):ℤ)*P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |M.diff i*positive (l i)| ≤ ∑ _i : I⊕J, (1:ℤ)*P := Finset.sum_le_sum fun i _ => by
           rw [abs_mul]; exact mul_le_mul (hb i) (low i) (abs_nonneg _) zero_le_one
         _ = _ := by simp
  have h := congrArg abs (shift_spec M.diff l (product_dvd_of_passes hpq M _ pass))
  change |P*shift M.diff l|=|-dot M.diff (fun i => positive (l i))| at h
  rw [abs_mul,abs_of_pos pp,abs_neg] at h
  apply (mul_le_mul_iff_of_pos_left pp).mp
  rw [h]
  exact bound.trans_eq (mul_comm _ _)


end PESSAnalysis.RandomFilteredDigits
