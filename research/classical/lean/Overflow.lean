import PeakRates
import Width
import CountedTree
import ZeroColumn

/-!
# Vanishing overflow for the prescribed cap

All integer rounding losses are absorbed into a fixed factor. Each
proper join and each of the two root terms has the same upper bound.
The proof is uniform over prefix boxes and all analytical choices in
the plan. It uses no assumptions about typicality or the second moment.
-/
namespace PESS.ClassicalBridge.Matrices.Peak
open ClassicalTree ClassicalMass.Transfer ClassicalSurvival.SixSeed
open Parameters Classical Filter Topology
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100001

variable {P : Params} {p q r s m : ℕ}

theorem zero_bound (m : ℕ) :
    (zeros m).card * 2^m ≤ 2^(617664*m/100000 + 192) :=
  by
    have hh : (∑ z, zeroWeight z) = coefficient 16 0 := by
      unfold coefficient
      apply Finset.sum_congr rfl
      intro z _
      rfl
    apply zero_rate
    rw [hh]
    exact zero_digit_sum

def target (m : ℕ) := (19980*m+99999)/100000

def envelope (m : ℕ) := (m+1)^162 * 2^(220 + target m)

def lower (m i j k l : ℕ) :=
  (18624*m/100000)*i + (19980*m/100000)*j +
  (19828*m/100000)*k + (19315*m/100000)*l

theorem lower_power {a p r m : ℕ} (h : chosen p r m a) :
    2^(r*m/100000) ≤ a := by
  obtain ⟨_,_,_,he⟩ := h
  apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans he

theorem product_lower (h : Sizes P p q r s m) (i j k l : ℕ) :
    2^lower m i j k l ≤ P.a^i * P.b^j * P.c^k * P.d^l := by
  unfold lower
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (lower_power h.level0) _)
    (Nat.pow_le_pow_left (lower_power h.level1) _))
    (Nat.pow_le_pow_left (lower_power h.level2) _))
    (Nat.pow_le_pow_left (lower_power h.level3) _)

theorem term_le {c D x e t : ℕ} (hc : c ≤ (m+1)^t * 2^x) (ht : t ≤ 162)
    (hl : 2^e ≤ D) (hx : x ≤ 220 + target m + e) :
    c ≤ envelope m * D := by
  unfold envelope
  rw [Nat.mul_assoc]
  refine hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ht) ?_)
  refine (Nat.pow_le_pow_right (by decide) hx).trans ?_
  rw [pow_add _ _ e]
  exact Nat.mul_le_mul_left _ hl

theorem proper_bound (h : Sizes P p q r s m) (k : ℕ) (hk : k ≤ 3) :
    (pool m k).card ≤ envelope m * denom P k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl | rfl | rfl | rfl
  · have H := product_lower h 1 0 0 0
    exact term_le (t:=0) (by simpa only [pow_zero, one_mul] using pool0 m)
      (by decide) H (by unfold target lower; omega)
  · have H := product_lower h 2 1 0 0
    exact term_le (t:=0) (by simpa only [pow_zero, one_mul] using pool1 m)
      (by decide) H (by unfold target lower; omega)
  · exact term_le (pool2 m) (by decide) (product_lower h 4 2 1 0) (by unfold target lower; omega)
  · exact term_le (pool3 m) (by decide) (product_lower h 8 4 2 1) (by unfold target lower; omega)

theorem labels_lower (h : Sizes P p q r s m) :
    2^(lower m 15 7 3 1 + m) ≤ Fintype.card (Label P) * 2^m := by
  rw [pow_add, card_labels]
  apply Nat.mul_le_mul_right
  simpa only [pow_one] using product_lower h 15 7 3 1

theorem zero_term (h : Sizes P p q r s m) :
    (zeros m).card ≤ envelope m * Fintype.card (Label P) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^m from pow_pos (by decide) _)
  rw [Nat.mul_assoc]
  exact term_le (t:=0) (x:=617664*m/100000+192)
    (by simpa only [pow_zero, one_mul] using zero_bound m)
    (by decide) (labels_lower h) (by unfold target lower; omega)

theorem exact_term (h : Sizes P p q r s m) (hm : 3 ≤ m) :
    (pool m 4).card ≤ envelope m * Fintype.card (Label P) * P.U := by
  have hw : 2^m ≤ (m+1)^8 * 2 * P.U := by
    have H : 2^m ≤ 2 * P.U * (m+6)^4 := by
      simpa only [ClassicalMass.population, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_ofNat] using (show ClassicalMass.population m ≤ 2 * P.U * (m+6)^4 by
          exact_mod_cast population_le_width h.prefix_width)
    rw [Nat.mul_assoc, Nat.mul_comm]
    refine H.trans (Nat.mul_le_mul_left _ ?_)
    rw [show (8:ℕ) = 2*4 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    have hh := Nat.mul_le_mul_left m hm
    rw [sq, Nat.add_mul, Nat.mul_add, one_mul, Nat.mul_one]
    omega
  have H : (pool m 4).card * ((m+1)^8 * 2) ≤ envelope m * (Fintype.card (Label P) * 2^m) := by
    apply term_le (t:=8) (x:=617664*m/100000+192+1) _ (by decide) (labels_lower h)
      (by unfold target lower; omega)
    rw [pow_succ 2 (617664*m/100000+192), Nat.mul_comm (pool m 4).card, Nat.mul_assoc, Nat.mul_comm 2 (pool m 4).card]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (pool4 m))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^m from pow_pos (by decide) _)
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ H).trans (le_of_eq (by ac_rfl))


theorem work_bound (h : Sizes P p q r s m) (hm : 3 ≤ m) :
    workBound P m ≤ 32 * (envelope m : ℝ) := by
  let _ : Nonempty (Label P) := ⟨(pack P.a P.b P.c P.d).symm default⟩
  have ha (k : ℕ) (hk : k ≤ 3) :
      (pool m k).card / (denom P k : ℝ) ≤ envelope m := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (denom_pos P k))).mpr
    exact_mod_cast proper_bound h k hk
  have hb : (pool m 4).card / (P.U:ℝ) ≤
      (envelope m : ℝ) * Fintype.card (Label P) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P.U))).mpr
    exact_mod_cast exact_term h hm
  have hc : ((zeros m).card : ℝ) ≤ (envelope m : ℝ) * Fintype.card (Label P) := by
    exact_mod_cast zero_term h
  have hd : ((zeros m).card + (pool m 4).card / (P.U:ℝ)) / Fintype.card (Label P) ≤
      2 * (envelope m : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    rw [mul_assoc, two_mul]
    exact add_le_add hc hb
  unfold workBound
  rw [subtreeCost, subtreeCost, subtreeCost, subtreeCost]
  linarith only [hd, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide)]

/-- An elementary majorant, uniform in the position of every full box. -/
def error (m : ℕ) : ℝ := (32 * 2^220) / ((m:ℝ)+1)

theorem normalized (m : ℕ) :
    (32 * (envelope m : ℝ)) / (Execution.cap m : ℝ) ≤ error m := by
  unfold error
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Execution.cap_pos m)) (by positivity)).mpr
  suffices 32 * envelope m * (m+1) ≤ 32 * 2^220 * Execution.cap m by exact_mod_cast this
  change 32 * ((m+1)^162 * 2^(220 + target m)) * (m+1) ≤
    32 * 2^220 * ((m+1)^300 * 2^target m)
  rw [pow_add]
  calc
    _ = 32 * 2^220 * ((m+1)^163 * 2^target m) := by
      rw [pow_succ (m+1) 162]
      have eq (a b c d e : ℕ) : a * (b * (c * d)) * e = a * c * (b * e * d) := by ac_rfl
      exact eq _ _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by decide)))

theorem overflow_bound (D : Plan P m) (qBox : Point (m+6))
    (h : Sizes P p q r s m) (hm : 3 ≤ m) (hc : D.cap = Execution.cap m) :
    (trial D qBox).overflow ≤ error m := by
  refine (overflow D qBox).trans ?_
  rw [hc]
  exact (div_le_div_of_nonneg_right (work_bound h hm) (by positivity)).trans (normalized m)

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  unfold error
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (32 * 2^220 : ℝ)).comp (tendsto_add_atTop_nat 1)

theorem uniform_overflow (Q : ℕ → Params) (plans : ∀ m : ℕ, Plan (Q m) m)
    (hs : ∀ᶠ m in atTop, Sizes (Q m) p q r s m)
    (hc : ∀ᶠ m in atTop, (plans m).cap = Execution.cap m) :
    ∀ᶠ m in atTop, ∀ box : Point (m+6), (trial (plans m) box).overflow ≤ error m := by
  filter_upwards [hs, hc, eventually_ge_atTop 3] with m h hcap hm box
  exact overflow_bound _ box h hm hcap

set_option pp.fullNames true
#print axioms zero_bound
#print axioms product_lower
#print axioms proper_bound
#print axioms zero_term
#print axioms exact_term
#print axioms work_bound
#print axioms normalized
#print axioms overflow_bound
#print axioms error_limit
#print axioms uniform_overflow
end
end PESS.ClassicalBridge.Matrices.Peak
