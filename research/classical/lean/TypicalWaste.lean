import Typical
import Waste
import Width

/-!
## Eliminating the discarded-mass hypothesis

The numerical typicality tests, side schedule and two moment estimates
now suffice for the deterministic search with its actual matrix encoding.
The exponential tail controls discarded mass on every full box.
-/

namespace PESS.ClassicalBridge.Matrices.Encoding
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival Parameters Typical
open Finset Filter Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def concrete (P : Params) (m cap : ℕ) (hc : 0 < cap) : Plan P m :=
  plan P cap hc typical

def error (C c : ℝ) (m : ℕ) : ℝ :=
  40 * C * (((m:ℝ)+6)^4 * Real.exp (-(m:ℝ)*c))

theorem error_limit (C c : ℝ) (hc : 0 < c) : Tendsto (error C c) atTop (𝓝 0) := by
  have he := tendsto_pow_const_mul_const_pow_of_lt_one 4 (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  have h := (((he.comp (tendsto_add_atTop_nat 6)).mul_const
    (Real.exp (6*c))).const_mul (40*C))
  rw [zero_mul, mul_zero] at h
  apply h.congr'
  refine Eventually.of_forall (fun m => ?_)
  simp only [Function.comp_apply, error, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [mul_assoc (((m:ℝ)+6)^4), ← Real.exp_add]
  ring_nf

theorem concrete_waste {P : Params} {m : ℕ} (hm : 2 ≤ m)
    (cap : ℕ) (hc : 0 < cap) (q : Point (m+6))
    (hwidth : P.U = width m P.a P.b P.c P.d) {C c : ℝ}
    (ht : (∑ v : Columns m, if typical v then 0 else prob v) ≤
      C * Real.exp (-(m:ℝ)*c)) :
    (trial (concrete P m cap hc) q).waste ≤ error C c m := by
  apply (waste_bound P cap hc typical q (typical_shape hm)).trans
  have hp : (0:ℝ) < P.U := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_iff₀ hp]
  have hw : 0 ≤ ∑ v : Columns m, if typical v then 0 else prob v := by
    refine sum_nonneg (fun v _ => ?_)
    split
    · exact le_rfl
    · exact prob_nonneg v
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (population_le_width hwidth) (show (0:ℝ) ≤ 20 by norm_num)) ht hw (by positivity))
  unfold error
  exact le_of_eq (by ring)

/-- Only the method-of-types population inequalities are needed to bound
waste, independently of the box and of the choice of a positive cap. -/
theorem uniform_waste (h : Rates) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ m in atTop,
      ∀ P : Params, P.U = width m P.a P.b P.c P.d →
      ∀ (cap : ℕ) (hc : 0 < cap) (q : Point (m+6)),
        (trial (concrete P m cap hc) q).waste ≤ ε m := by
  obtain ⟨C,c,_,hc,hbound⟩ := atypical_mass h
  refine ⟨error C c, error_limit C c hc, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with m hm P hw cap hp q
  exact concrete_waste hm cap hp q hw (hbound m hm)

/-- Conditional legal-input theorem. No hypothesis about discarded mass or
the correctness of the encoding, label prescription or search is needed. -/
theorem two_moments (Q : ℕ → Params) (cap : ℕ → ℕ) (hc : ∀ m, 0 < cap m)
    (p₀ p₁ p₂ p₃ : ℕ)
    (hs : ∀ᶠ m in atTop, Sizes (Q m) p₀ p₁ p₂ p₃ m) (hr : Rates)
    (variance work : ℕ → ℝ)
    (hv : Tendsto variance atTop (𝓝 0)) (ho : Tendsto work atTop (𝓝 0))
    (hb : ∀ᶠ m in atTop, ∀ q ∈ boxes (side (Q m) m) (budget m),
      (trial (concrete (Q m) m (cap m) (hc m)) q).second ≤ variance m ∧
      (trial (concrete (Q m) m (cap m) (hc m)) q).overflow ≤ work m) :
    Tendsto (fun m => fraction (fun a : Legal (m+6) (budget m) =>
      failed (Q m) (success (concrete (Q m) m (cap m) (hc m))) a.val)) atTop (𝓝 0) := by
  obtain ⟨ε,he,hew⟩ := uniform_waste hr
  apply conditional_limit Q (fun m => concrete (Q m) m (cap m) (hc m))
    p₀ p₁ p₂ p₃ hs ε variance work he hv ho
  filter_upwards [hs, hb, hew] with m h₁ h₂ h₃ q hq
  exact ⟨h₃ (Q m) h₁.prefix_width (cap m) (hc m) q, h₂ q hq⟩

end
end PESS.ClassicalBridge.Matrices.Encoding

#print axioms PESS.ClassicalBridge.Matrices.Encoding.error_limit
#print axioms PESS.ClassicalBridge.Matrices.Encoding.concrete_waste
#print axioms PESS.ClassicalBridge.Matrices.Encoding.uniform_waste
#print axioms PESS.ClassicalBridge.Matrices.Encoding.two_moments
