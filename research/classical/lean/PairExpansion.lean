import Search
import FibresMap
import RankBudget

/-! Expand the normalized variance on a full box as an actual count
of prefix offsets. Keep the negative term for the regular pairs. -/

namespace PESS.ClassicalBridge.Matrices.Pairs
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalSurvival.SixSeed
open SparseProjection Fibre Typical Finset Classical Filter Topology
noncomputable section
set_option maxHeartbeats 450000
variable {m : ℕ}
abbrev actual (P : Params) (m : ℕ) :=
  Encoding.concrete P m (ClassicalTree.Execution.cap m) (ClassicalTree.Execution.cap_pos m)

def candidates (m : ℕ) : Finset (Columns m) :=
  univ.filter fun v => typical v ∧ 0 < prob v ∧ A v 1 ≠ 0

theorem mem {v : Columns m} :
    v ∈ candidates m ↔ typical v ∧ 0 < prob v ∧ A v 1 ≠ 0 := by
  simp [candidates]

def both (P : Params) (q : Point (m+6)) (v w : Columns m) : Finset (Prefix P m) :=
  univ.filter fun u => solves (sample P q u) (total ∘ v) ∧ solves (sample P q u) (total ∘ w)

def labelHit (P : Params) (q : Point (m+6)) (v w : Columns m) (u : Prefix P m) :=
  Encoding.labels P (sample P q u) v = Encoding.labels P (sample P q u) w

def same (P : Params) (q : Point (m+6)) (v w : Columns m) :=
  (both P q v w).filter (labelHit P q v w)

def contribution (P : Params) (q : Point (m+6)) (v w : Columns m) : ℝ :=
  ((Fintype.card (Label P) : ℝ) * (same P q v w).card - (both P q v w).card) /
    (P.U : ℝ)^m * (20 * (population m : ℝ))^2

theorem total_ne (v : Columns m) (h : total ∘ v ≠ 0) : A v 1 ≠ 0 := by
  intro he
  apply h
  funext i
  have hh := congrFun he i
  rw [A_one, Pi.zero_apply] at hh
  exact_mod_cast hh

theorem weight_eq (P : Params) (hm : 2 ≤ m) (x : Point m) (v : Columns m) :
    weight (actual P m) x v =
      if v ∈ candidates m ∧ solves x (total ∘ v) then prob v else 0 := by
  by_cases hp : prob v = 0
  · simp [weight, hp]
  have hpos := (prob_nonneg v).lt_of_ne (Ne.symm hp)
  unfold weight
  apply if_congr _ rfl rfl
  rw [mem]
  exact ⟨fun h => ⟨⟨h.2.1,hpos,total_ne v h.1.1⟩, h.1⟩, fun h =>
    Encoding.eligible_of_shape _ _ _ _ _ _ h.2 hpos h.1.1 (typical_shape hm v h.1.1)⟩

private theorem counted {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (x : ℝ) : (∑ i ∈ s, if p i then x else 0) = (s.filter p).card * x := by
  rw [← sum_filter, sum_const,nsmul_eq_mul]

def entry {L : Type} [Fintype L] [DecidableEq L] (p r : ℝ) (x y : L) :=
  p * r * ((if x = y then (Fintype.card L : ℝ) else 0) - 1)

private theorem entry_eq {L : Type} [Fintype L] [DecidableEq L] (p r : ℝ)
    (x y : L) (h : Prop) [Decidable h] (hh : x = y ↔ h) :
    entry p r x y = p * r * ((if h then (Fintype.card L : ℝ) else 0)-1) := by
  unfold entry
  by_cases g : x = y
  · rw [ite_eq_left g, ite_eq_left (hh.mp g)]
  · rw [ite_eq_right g, ite_eq_right (mt hh.mpr g)]

theorem entries {L R : Type} [Fintype R] [Fintype L] [DecidableEq L] (w : R → ℝ) (l : R → L) :
    pair w l = ∑ v, ∑ z, entry (w v) (w z) (l v) (l z) := rfl

theorem fixed_pair (P : Params) (hm : 2 ≤ m) (q : Point (m+6)) (v w : Columns m) :
    let T := trial (actual P m) q
    (∑ u, entry (T.w u v) (T.w u w) (T.label u v) (T.label u w)) =
      if v ∈ candidates m then
        if w ∈ candidates m then
          prob v * prob w * ((Fintype.card (Label (P)) : ℝ) *
            (same (P) q v w).card -
            (both (P) q v w).card)
        else 0
      else 0 := by
  let L : ℝ := Fintype.card (Label P)
  let hit := labelHit P q v w
  have hi (u : Prefix P m) :
      entry ((trial (actual P m) q).w u v) ((trial (actual P m) q).w u w)
        ((trial (actual P m) q).label u v) ((trial (actual P m) q).label u w) =
        weight (actual P m) (sample P q u) v * weight (actual P m) (sample P q u) w *
        ((if hit u then L else 0)-1) := by
    exact entry_eq _ _ ((trial (actual P m) q).label u v)
      ((trial (actual P m) q).label u w) (hit u) Iff.rfl
  dsimp only
  simp_rw [hi]
  change (∑ u : Prefix P m, weight (actual P m) (sample P q u) v *
    weight (actual P m) (sample P q u) w * ((if hit u then L else 0)-1)) = _
  simp_rw [weight_eq P hm]
  by_cases hv : v ∈ candidates m
  · by_cases hw : w ∈ candidates m
    · rw [ite_eq_left hv,ite_eq_left hw]
      calc
        _ = ∑ u ∈ both P q v w, prob v * prob w * ((if hit u then L else 0)-1) := by
          rw [both, sum_filter]
          apply sum_congr rfl
          intro u _
          simp only [hv,hw,true_and]
          by_cases h : solves (sample P q u) (total ∘ v) <;>
            by_cases g : solves (sample P q u) (total ∘ w) <;> simp [h,g]
        _ = _ := by
          have h : (∑ u ∈ both P q v w, if hit u then L else 0) =
              (same P q v w).card * L := by
            exact counted (both P q v w) hit L
          rw [← mul_sum, sum_sub_distrib,h,sum_const,nsmul_eq_mul,mul_one,mul_comm _ L]
    · simp [hw]
  · simp [hv]

private theorem divide {ι : Type} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by simp only [div_eq_mul_inv, sum_mul]

private theorem restr (m : ℕ) (f : Columns m → ℝ) :
    ∑ i ∈ candidates m, f i = ∑ i, if i ∈ candidates m then f i else 0 := by
  rw [← sum_filter]
  simp

theorem expansion (P : Params) (hm : 2 ≤ m) (q : Point (m+6)) :
    (trial (actual P m) q).second =
      ∑ w ∈ candidates m, prob w * ∑ v ∈ candidates m,
        prob v * contribution (P) q v w := by
  unfold Trial.second avg
  simp_rw [entries]
  rw [sum_comm]
  conv_lhs =>
    arg 1
    arg 1
    enter [2,v]
    rw [sum_comm]
  conv_rhs =>
    enter [2,w]
    rw [mul_sum]
  conv_rhs => rw [sum_comm]
  rw [show (trial (actual P m) q).τ = 1 / (20 * (population m : ℝ)) from rfl,
    show Fintype.card (Prefix (P) m) = (P).U ^ m by
      simp [Prefix]]
  simp only [restr, divide, Nat.cast_pow]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ candidates m
  · rw [ite_eq_left hv]
    apply sum_congr rfl
    intro w _
    rw [← divide, ← divide]
    rw [fixed_pair P hm q v w, ite_eq_left hv]
    by_cases hw : w ∈ candidates m
    · simp only [ite_eq_left hw]
      unfold contribution
      simp only [one_div, inv_pow, div_inv_eq_mul]
      ring
    · simp only [ite_eq_right hw,zero_div]
  · rw [ite_eq_right hv]
    apply sum_eq_zero
    intro w _
    rw [← divide, ← divide]
    rw [fixed_pair P hm q v w,ite_eq_right hv,zero_div,zero_div]

set_option pp.fullNames true
#print axioms weight_eq
#print axioms fixed_pair
#print axioms expansion

end
end PESS.ClassicalBridge.Matrices.Pairs
