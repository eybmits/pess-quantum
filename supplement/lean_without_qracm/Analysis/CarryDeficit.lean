import Analysis.IntegerStructure
import Mathlib.Tactic.Ring

/-! Deficit of the minimum-carry modular key in Appendix A. The first
block is a genuine integer subset-sum instance. Tail coordinates are
numbered from zero, and only the first k entries of w are used. -/
namespace PESS.CarryDeficit
open scoped BigOperators
open IntegerStructure

def partialWeight (w : ℕ → ℕ) (t : ℕ) : ℤ := ∑ j ∈ Finset.range t, (w j:ℤ)
def tailError (Q : ℤ) (w : ℕ → ℕ) (j : ℕ) : ℤ := (w j:ℤ) - Q*2^j
def tailDistance (Q : ℤ) (w : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, |tailError Q w j|
def carry (w : ℕ → ℕ) (t : ℕ) : ℤ := (w t:ℤ) - partialWeight w t
def lag (Q : ℤ) (w : ℕ → ℕ) (t : ℕ) : ℤ := Q*(2^t-1) - partialWeight w t

theorem lag_zero (Q : ℤ) (w : ℕ → ℕ) : lag Q w 0 = 0 := by simp [lag, partialWeight]
theorem lag_step (Q : ℤ) (w : ℕ → ℕ) (t : ℕ) :
    lag Q w (t+1) = 2*lag Q w t + Q - carry w t := by
  simp only [lag, carry, partialWeight, pow_succ, Finset.sum_range_succ]
  ring
theorem tail_step (Q : ℤ) (w : ℕ → ℕ) (t : ℕ) :
    tailError Q w t = lag Q w t - lag Q w (t+1) := by
  simp only [tailError,lag,partialWeight,pow_succ,Finset.sum_range_succ]
  ring

theorem lag_upper {Q δ : ℤ} {w : ℕ → ℕ} {k : ℕ}
    (step : ∀ j < k, Q - carry w j ≤ δ) :
    ∀ t ≤ k, lag Q w t ≤ (2^t-1)*δ := by
  intro t
  induction t with
  | zero => simp [lag_zero]
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have h' := step t (by omega)
    rw [lag_step, pow_succ]
    linarith

theorem lag_above {Q δ : ℤ} {w : ℕ → ℕ} {k : ℕ}
    (step : ∀ j < k, Q - carry w j ≤ δ) (hδ : 0 < δ) (hend : 0 < lag Q w k) :
    ∀ t ≤ k, -δ < lag Q w t := by
  intro t ht
  by_contra! h
  have persist (u : ℕ) (hu : t+u ≤ k) : lag Q w (t+u) ≤ -δ := by
    induction u with
    | zero => simpa using h
    | succ u ih =>
      rw [show t+(u+1) = (t+u)+1 by omega, lag_step]
      have a := ih (by omega)
      have b := step (t+u) (by omega)
      omega
  have bad := persist (k-t) (by omega)
  rw [Nat.add_sub_of_le ht] at bad
  omega

theorem tail_variation {Q δ : ℤ} {w : ℕ → ℕ} {k : ℕ}
    (step : ∀ j < k, Q - carry w j ≤ δ) (hδ : 0 < δ) (hend : 0 < lag Q w k) :
    tailDistance Q w k < 3*2^k*δ := by
  have bounds (t : ℕ) (ht : t ≤ k) : |lag Q w t| ≤ 2^t*δ := by
    have hi := lag_upper step t ht
    have lo := lag_above step hδ hend t ht
    have hp : (1:ℤ) ≤ 2^t := one_le_pow₀ (by decide) 
    have hm := mul_le_mul_of_nonneg_right hp hδ.le
    apply abs_le.mpr
    constructor <;> linarith
  have each (j : ℕ) (hj : j ∈ Finset.range k) :
      |tailError Q w j| ≤ 3*(2^j*δ) := by
    have h0 := bounds j (Nat.le_of_lt (Finset.mem_range.mp hj))
    have h1 := bounds (j+1) (Finset.mem_range.mp hj)
    rw [pow_succ] at h1
    rw [tail_step]
    have h := abs_sub (lag Q w j) (lag Q w (j+1))
    linarith
  have H := Finset.sum_le_sum each
  have g := geom_sum_mul (2:ℤ) k
  norm_num at g
  calc
    tailDistance Q w k ≤ ∑ j ∈ Finset.range k, 3*(2^j*δ) := H
    _ = 3*((2^k-1)*δ) := by rw [← Finset.mul_sum, ← Finset.sum_mul,g]
    _ < _ := by linarith

def residueSupport {l : ℕ} (a : Fin l → ℕ) (q : ℕ) := (support a).image (· % q)
def residueDeficit {l : ℕ} (a : Fin l → ℕ) (q : ℕ) := 2^l - (residueSupport a q).card

theorem prefix_le_modular {l : ℕ} (a : Fin l → ℕ) (q : ℕ) : deficit a ≤ residueDeficit a q :=
  Nat.sub_le_sub_left Finset.card_image_le _

theorem range_le_modular {l : ℕ} (a : Fin l → ℕ) (q : ℕ) (hq : 0 < q) :
    (2:ℤ)^l - q ≤ (residueDeficit a q:ℤ) := by
  have h : residueSupport a q ⊆ Finset.range q := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hr := Finset.card_le_card h
  rw [Finset.card_range] at hr
  have H : (residueSupport a q).card ≤ 2^l :=
    Finset.card_image_le.trans (support_card_le a)
  simp only [residueDeficit,Nat.cast_sub H,Nat.cast_pow,Nat.cast_ofNat]
  omega

theorem abs_lag {Q : ℤ} {w : ℕ → ℕ} (t : ℕ) : |lag Q w t| ≤ tailDistance Q w t := by
  induction t with
  | zero => simp [lag_zero,tailDistance]
  | succ t ih =>
    have e := tail_step Q w t
    rw [show lag Q w (t+1) = lag Q w t - tailError Q w t by omega]
    have h := abs_sub (lag Q w t) (tailError Q w t)
    have h' : tailDistance Q w (t+1) = tailDistance Q w t + |tailError Q w t| :=
      Finset.sum_range_succ _ _
    rw [h']; omega

theorem abs_carry {Q : ℤ} {w : ℕ → ℕ} {k t : ℕ} (ht : t < k) :
    |carry w t-Q| ≤ tailDistance Q w k := by
  have H : carry w t-Q = tailError Q w t + lag Q w t := by unfold carry tailError lag; ring
  have h := abs_add_le (tailError Q w t) (lag Q w t)
  have hi := abs_lag (Q:=Q) (w:=w) t
  have hs : tailDistance Q w (t+1) ≤ tailDistance Q w k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (by intros; positivity)
  rw [show tailDistance Q w (t+1) = tailDistance Q w t + |tailError Q w t| from
    Finset.sum_range_succ _ _] at hs
  rw [H]; omega

def minCarry (w : ℕ → ℕ) (k : ℕ) (hk : 0 < k) : ℤ :=
  ((Finset.range k).image (carry w)).min' ((Finset.nonempty_range_iff.mpr hk.ne').image _)

theorem minCarry_spec (w : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    (∃ j < k, carry w j = minCarry w k hk) ∧ ∀ j < k, minCarry w k hk ≤ carry w j := by
  constructor
  · obtain ⟨j,hj,h⟩ := Finset.mem_image.mp (Finset.min'_mem _ ((Finset.nonempty_range_iff.mpr hk.ne').image (carry w)))
    exact ⟨j,Finset.mem_range.mp hj,h⟩
  · intro j hj
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)

/-- The actual minimum carry, its positive modulus and the lower bound on the
number of duplicate prefix residues. The four displayed assumptions are the upper
and lower size choices for Q, the nonnegative prefix error, and the original
pigeonhole promise, expressed by splitting the input into a prefix and a tail. -/
theorem minimum_carry_deficit {l k : ℕ} (a : Fin l → ℕ) (ha : Monotone a)
    (w : ℕ → ℕ) (hk : 0 < k)
    (hsmall : 8*(distance a + tailDistance (2^l) w k) ≤ 2^l)
    (hlarge : 2^l < 16*(distance a + tailDistance (2^l) w k))
    (he : 0 ≤ spanError a)
    (hp : (total a:ℤ)+partialWeight w k+1 < (2:ℤ)^l*2^k) :
    let q := (minCarry w k hk).toNat
    0 < q ∧ q < 2^l ∧ (2:ℤ)^l*(2^l) <
      48*((l:ℤ)+k)*((2:ℤ)^l*2^k)*(residueDeficit a q:ℤ) := by
  let Q : ℤ := 2^l
  let B : ℤ := 2^k
  let c := minCarry w k hk
  let d := Q-c
  let q := c.toNat
  let F : ℤ := residueDeficit a q
  change 0 < q ∧ q < 2^l ∧ Q*Q < 48*((l:ℤ)+k)*(Q*B)*F
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hB : 2 ≤ B := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    dsimp [B]; rw [pow_succ]; have : (1:ℤ) ≤ 2^i := one_le_pow₀ (by decide); omega
  have hdA : 0 ≤ distance a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨⟨j,hj,hjc⟩,hle⟩ := minCarry_spec w k hk
  have hcA := (abs_le.mp (abs_carry (Q:=Q) (w:=w) hj)).1
  change 8*(distance a + tailDistance Q w k) ≤ Q at hsmall
  change Q < 16*(distance a + tailDistance Q w k) at hlarge
  rw [hjc] at hcA
  have hc : 0 < c := by dsimp [c]; omega
  have cast : (q:ℤ) = c := Int.toNat_of_nonneg hc.le
  have ep : spanError a < lag Q w k := by
    change (total a:ℤ)+partialWeight w k+1 < Q*B at hp
    change (total a:ℤ)+1-Q < Q*(B-1)-partialWeight w k
    linarith
  have hend := lt_of_le_of_lt he ep
  have st (t : ℕ) (ht : t < k) : Q - carry w t ≤ d := by
    have h := hle t ht; change Q-carry w t ≤ Q-minCarry w k hk; omega
  have up : lag Q w k ≤ (B-1)*d := lag_upper st k le_rfl
  have hd : 0 < d := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B-1 by omega) h
    omega
  have hq : 0 < q := by omega
  have hqQ : (q:ℤ) < Q := by dsimp [d] at hd; omega
  refine ⟨hq,by dsimp [Q] at hqQ; exact_mod_cast hqQ,?_⟩
  have hdf : d ≤ F := by
    have H := range_le_modular a q hq
    change Q-(q:ℤ) ≤ F at H
    dsimp [d]; omega
  have hdfB := mul_le_mul_of_nonneg_left hdf (show 0 ≤ B by omega)
  have heF : spanError a ≤ B*F := by nlinarith only [ep,up,hdfB,hd]
  have hpf : (deficit a:ℤ) ≤ F := by dsimp [F]; exact_mod_cast prefix_le_modular a q
  have hs := sorted_structure a ha
  have hpositive : 0 ≤ (l:ℤ) := by positivity
  have hpre : distance a ≤ 2*(l:ℤ)*(F+B*F) :=
    hs.trans (by have h := mul_le_mul_of_nonneg_left (add_le_add hpf heF)
                    (show (0:ℤ) ≤ 2*l by positivity); omega)
  have ht : tailDistance Q w k < 3*B*d := tail_variation st hd hend
  have fpos : 0 ≤ F := by dsimp [F]; positivity
  have BF := mul_le_mul_of_nonneg_right hB fpos
  have hbound : 2*(l:ℤ)*(F+B*F) ≤ 3*l*(B*F) := by
    have H := mul_le_mul_of_nonneg_left BF hpositive
    nlinarith only [H]
  have hkz : (1:ℤ) ≤ k := by exact_mod_cast hk
  have hK := mul_le_mul_of_nonneg_right hkz (show 0 ≤ B*F from mul_nonneg (by omega) fpos)
  have hlast : Q < 48*((l:ℤ)+k)*(B*F) := by
    nlinarith only [hlarge,hpre,hbound,ht,hdfB,hK]
  have final := mul_lt_mul_of_pos_left hlast hQ
  convert final using 1; ring
end PESS.CarryDeficit
