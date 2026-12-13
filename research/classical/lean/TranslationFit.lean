import ExceptionalRates
import Schedule

/-! The displacement of the translations is asymptotically small
compared with a prefix side, even after charging all m boundaries. -/

namespace PESS.ClassicalBridge.Parameters
open ClassicalMass Filter Topology
noncomputable section

private theorem fit_of_regular {U L x : ℝ} (hu : 0 < U) (hl : U ≤ 64*L)
    (h : x / U^3 * (20 * L)^2 < 1 / 16) : x ≤ U := by
  have hw : (U/4)^2 ≤ (20*L)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  by_contra! hgt
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
  have hh := mul_le_mul hgt.le hw (by positivity) (by linarith)
  linarith

theorem fit_of_rate {m C : ℕ} {P : Params} (h : Sizes P p₀ p₁ p₂ p₃ m)
    (ht : regularError p₀ p₁ p₂ p₃ (C:ℝ) m < 1/16) :
    4*C*m*(P.a*P.b*P.c*P.d) ≤ P.U := by
  have hU : 0 < (P.U:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : P.U ≤ 64 * population m := by
    have hc := prefix_fit m P.a P.b P.c P.d
    rw [← h.prefix_width,budget_eq] at hc
    have hh := Nat.le_mul_of_pos_right P.U (show 0 < (m+6)^4 by positivity)
    omega
  have hb := fit_of_regular hU (show (P.U:ℝ) ≤ 64 * (population m:ℝ) by exact_mod_cast hu)
    ((regular_rate h C (Nat.cast_nonneg _)).trans_lt ht)
  rw [← Nat.mul_assoc _ _ P.d, ← Nat.mul_assoc _ _ P.c, ← Nat.mul_assoc _ _ P.b]
  exact_mod_cast hb

theorem eventually_fit (C : ℕ) :
    ∀ᶠ m in atTop, 4*C*m*((settings m).a*(settings m).b*(settings m).c*(settings m).d) ≤
      (settings m).U := by
  have h := (regular_limit p₀ p₁ p₂ p₃ C).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))
  filter_upwards [sizes,h] with m hs hm
  exact fit_of_rate hs hm

set_option pp.fullNames true
#print axioms fit_of_rate
#print axioms eventually_fit
end
end PESS.ClassicalBridge.Parameters
