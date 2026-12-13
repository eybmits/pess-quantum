import Parameters

/-!
For any positive width chosen by the prescribed rounding rule, completing
the last step of the division loses at most a factor of two. This yields
a polynomial upper bound for the ratio of 2^m to the prefix width.
-/

namespace PESS.ClassicalBridge.Parameters
open ClassicalMass

variable {P : Params} {m : ℕ}

theorem width_lower (h : P.U = width m P.a P.b P.c P.d) :
    budget m < 2 * P.U * (m+6)^4 := by
  let step := 2 * (P.a*P.b*P.c*P.d)
  let d := step * (m+6)^4
  let k := budget m / d
  change P.U = step*k at h
  have hk : 1 ≤ k := by
    have hu := NeZero.pos P.U
    by_contra! hz
    rw [h, show k = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz), mul_zero] at hu
    omega
  have hd : 0 < d := by
    have ha := NeZero.pos P.a
    have hb := NeZero.pos P.b
    have hc := NeZero.pos P.c
    have he := NeZero.pos P.d
    unfold d step
    positivity
  calc
    _ = d*k + budget m % d := (Nat.div_add_mod _ _).symm
    _ < d*k + d := Nat.add_lt_add_left (Nat.mod_lt _ hd) _
    _ = d*(k+1) := by rw [mul_add, mul_one]
    _ ≤ d*(2*k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [h]; unfold d; ring

theorem population_le_width (h : P.U = width m P.a P.b P.c P.d) :
    (population m : ℝ) ≤ 2 * P.U * ((m:ℝ)+6)^4 := by
  have hb : population m ≤ budget m := by
    rw [budget_eq]
    have hp : 0 < population m := by unfold population; positivity
    omega
  exact_mod_cast hb.trans (width_lower h).le

end PESS.ClassicalBridge.Parameters

#print axioms PESS.ClassicalBridge.Parameters.width_lower
#print axioms PESS.ClassicalBridge.Parameters.population_le_width
