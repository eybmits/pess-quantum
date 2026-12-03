import Analysis.IntegerHeadlineStructure
import Analysis.IntegerSmallSelections
import Analysis.IntegerSmallLiftWork

/-! Compute the small-distance kernel and its actual decoder from the input.
The only searches are for the first dyadic scale and the first index attaining
the visible minimum carry. Neither search tests an unknown collision. -/
namespace PESS.IntegerSmallPlan
open scoped BigOperators
open IntegerStructure IntegerLift IntegerKey IntegerPermutation CarryDeficit

structure Kernel {l n : ℕ} (b : Fin l → ℕ) (a : Fin n → ℕ) where
  q : ℕ
  positive : 0<q
  fits : q<2^l
  liftPair : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n)
  valid : ∀ s t, s≠t → value b s % q=value b t % q →
    (liftPair s t).1≠(liftPair s t).2 ∧ value a (liftPair s t).1=value a (liftPair s t).2
  maskCode : IntegerSmallLiftWork.Implementation liftPair
  setup : ℕ
  setup_le : setup ≤ 10*n+17

private def actualKernel {l k : ℕ} (a : Fin l → ℕ) (ha : Monotone a) (w : ℕ → ℕ)
    (hsmall : 8*(distance a + tailDistance (2^l) w k) ≤ 2^l)
    (hlarge : 2^l < 16*(distance a + tailDistance (2^l) w k))
    (hp : (total a:ℤ)+partialWeight w k+1 < (2:ℤ)^l*2^k) :
    Kernel a (input (k:=k) a w) := by
  let totals := IntegerSmallLiftWork.walkSum a (fun _ => true) (List.finRange l)
  let pow := IntegerSmallSelections.scale 0 l
  let pre := totals.2+pow.cost+7
  have tsum : totals.1=total a := by
    simpa only [totals,IntegerSmallLiftWork.selected,Finset.filter_true_of_mem,Finset.filter_true,
      value,total] using IntegerSmallLiftWork.prefix_sum a (fun _ => true)
  have error : (totals.1:ℤ)+1-pow.power=spanError a := by
    rw [tsum,IntegerSmallSelections.scale_power]; rfl
  have preCost : pre ≤ 10*l+13 := by
    simp only [pre,totals,pow,IntegerSmallLiftWork.walk_cost,List.length_finRange,IntegerSmallSelections.scale_cost]
    omega
  if branch : (totals.1:ℤ)+1-pow.power < 0 then
    have he : spanError a<0 := error ▸ branch
    let q := totals.1+1
    have hq : q < 2^l := by
      unfold spanError at he
      dsimp [q]; rw [tsum]; exact_mod_cast (show (total a:ℤ)+1 < (2:ℤ)^l by omega)
    refine ⟨q, Nat.succ_pos _,hq,(fun s t => (joined s ∅,joined t ∅)),?_,
      IntegerSmallLiftWork.implementation a none,pre,by omega⟩
    intro s t hst hm
    have hb (v : Finset (Fin l)) : value a v < q := by
      change value a v < totals.1+1
      rw [tsum]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ v) (by simp))
    rw [Nat.mod_eq_of_lt (hb s),Nat.mod_eq_of_lt (hb t)] at hm
    exact ⟨different hst _ _,by simpa [joined_sum] using hm⟩
  else
    have he : ¬spanError a<0 := error ▸ branch
    have hk : 0 < k := by
      by_contra! hz
      obtain rfl := Nat.eq_zero_of_le_zero hz
      simp [partialWeight] at hp; unfold spanError at he; omega
    let state := IntegerSmallSelections.minimum w k
    let q := state.value.toNat
    let j := state.atIndex
    obtain ⟨minValue,firstIndex⟩ := IntegerSmallSelections.minimum_select w k hk
    have hj : j<k ∧ carry w j = minCarry w k hk := by
      dsimp only [j,state]
      rw [firstIndex]
      exact Nat.find_spec (minCarry_spec w k hk).1
    have hh := minimum_carry_deficit a ha w hk hsmall hlarge (by omega) hp
    have pos : 0 < q := by simpa only [q,state,minValue] using hh.1
    have cast : (q:ℤ) = minCarry w k hk := by dsimp only [q,state] at pos ⊢; omega
    have Hb := (abs_le.mp (abs_carry (Q:=(2:ℤ)^l) (w:=w) hj.1)).1
    rw [hj.2,← cast] at Hb
    have Habs := Finset.abs_sum_le_sum_abs (offset a) Finset.univ
    rw [sum_offset] at Habs
    change |spanError a| ≤ distance a at Habs
    have E := (abs_le.mp Habs).2
    unfold spanError at E
    have hd : 0 ≤ distance a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have ht : 0 ≤ tailDistance ((2:ℤ)^l) w k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have tot : total a < 2*q := by exact_mod_cast (show (total a:ℤ) < 2*q by omega)
    let idx : Fin k := ⟨j,hj.1⟩
    exact ⟨q,pos,by simpa only [q,state,minValue] using hh.2.1,recover a idx,
      fun _ _ => recover_correct a w q idx (hj.2.trans cast.symm) tot,
      IntegerSmallLiftWork.implementation a (some idx),pre+state.cost+2,by
        have measured := IntegerSmallSelections.minimum_cost w k
        dsimp only [state]; omega⟩

structure Plan {n : ℕ} (a : Fin n → ℕ) (A : ℤ) where
  m : ℕ
  len : m≤n
  weights : Fin m → ℕ
  upper : (2:ℤ)^m<16*A
  key : Kernel weights a

private def planAt (x : ℕ → ℕ) (l k n : ℕ) (dims : l+k=n)
    (hs : Monotone (weights x n)) (hp : total (weights x n)+1<2^n)
    (lo : 8*distance (weights x n) ≤ 2^l) (hi : 2^l < 16*distance (weights x n)) :
    Plan (weights x n) (distance (weights x n)) := by
  subst n
  have hm : Monotone (weights x l) := fun i j hij => hs (show Fin.castAdd k i ≤ Fin.castAdd k j from hij)
  have p' : (total (weights x (l+k)):ℤ)+1 < (2:ℤ)^(l+k) := by exact_mod_cast hp
  rw [split_total,pow_add] at p'
  let K := actualKernel (weights x l) hm (suffix x l)
    (by rw [←split_distance]; exact lo) (by rw [←split_distance]; exact hi) p'
  exact ⟨l,by omega,weights x l,hi,(input_eq x l k) ▸ K⟩

private def dyadic (A : ℤ) (n : ℕ) (_h : 8*A ≤ (2:ℤ)^n) : ℕ :=
  (IntegerSmallSelections.scale A n).first.getD 0

private theorem dyadic_bounds (A : ℤ) (n : ℕ) (pos : 0<A) (h : 8*A ≤ (2:ℤ)^n) :
    let l := dyadic A n h
    l≤n ∧ 8*A ≤ (2:ℤ)^l ∧ (2:ℤ)^l < 16*A := by
  let ex : ∃ j : ℕ, 8*A ≤ (2:ℤ)^j := ⟨n,h⟩
  have low := Nat.find_spec ex
  simp only [dyadic,IntegerSmallSelections.scale_select A n h,Option.getD_some]
  change Nat.find ex≤n ∧ _ ∧ _
  refine ⟨Nat.find_min' ex h,low,?_⟩
  have nz : Nat.find ex≠0 := by intro hx; rw [hx,pow_zero] at low; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have before := Nat.find_min ex (show j < Nat.find ex by omega)
  change (2:ℤ)^(Nat.find ex)<_
  rw [hj,pow_succ]
  omega

/-- The sorted prefix and the map of its witnesses back to the input. This
constructor performs the same two finite selections on every run. -/
def make {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (hsz : 8*distance (weights (sorted a) n) ≤ 2^n) :
    Plan a (distance (weights (sorted a) n)) := by
  let b := weights (sorted a) n
  let A := distance b
  have hp : total b+1<2^n := by simpa only [b,total_invariant] using promise
  have ha : 0<A := by
    have he : spanError b<0 := by
      have e : (total b:ℤ)+1 < (2:ℤ)^n := by exact_mod_cast hp
      unfold spanError; omega
    have hh := Finset.abs_sum_le_sum_abs (offset b) Finset.univ
    rw [sum_offset] at hh
    change |spanError b|≤A at hh
    rw [abs_of_neg he] at hh
    omega
  let l := dyadic A n hsz
  have h := dyadic_bounds A n ha hsz
  let k := n-l
  have dim : l+k=n := by have hl : l≤n := h.1; dsimp [k]; omega
  let p := planAt (sorted a) l k n dim (entire a ▸ Tuple.monotone_sort a) hp h.2.1 h.2.2
  refine ⟨p.m,p.len,p.weights,p.upper,p.key.q,p.key.positive,p.key.fits,
    fun s t => (back a (p.key.liftPair s t).1,back a (p.key.liftPair s t).2),?_,
    IntegerSmallLiftWork.permute p.key.maskCode (Tuple.sort a),p.key.setup,p.key.setup_le⟩
  intro s t ne eq
  obtain ⟨hn,he⟩ := p.key.valid s t ne eq
  exact ⟨fun e => hn (back_injective a e),(back_value ..).trans (he.trans (back_value ..).symm)⟩

/-- Cost after sorting and computing the distance. Generating the prefix
weight array is charged by its length; the suffix minimum is paid only in the
branch that executes it. -/
def prepareWork {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hsz : 8*distance (weights (sorted a) n) ≤ 2^n) :=
  let p := make a hp hsz
  (IntegerSmallSelections.scale (distance (weights (sorted a) n)) n).cost+
    p.key.setup+3*p.m+6

theorem prepareWork_le {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hsz : 8*distance (weights (sorted a) n) ≤ 2^n) :
    prepareWork a hp hsz ≤ 19*n+27 := by
  have K := (make a hp hsz).key.setup_le
  have m := (make a hp hsz).len
  simp only [prepareWork,IntegerSmallSelections.scale_cost]
  omega

end PESS.IntegerSmallPlan
