import Analysis.IntegerSmallPlan
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer QRACM near case reduces to a modular key with the required
exponential budget. The lift keeps the indices of the unsorted input. -/
namespace PESS.QRACMNear

open IntegerStructure IntegerKey IntegerPermutation

private theorem small_distance {n : ℕ} (a : ℤ) (hn : 15 ≤ n)
    (ha : a^5 ≤ (2 : ℤ)^(4*n)) : 8*a ≤ (2 : ℤ)^n := by
  by_contra! h
  have hw : ((2 : ℤ)^n)^5 < (8*a)^5 :=
    pow_lt_pow_left₀ h (by positivity) (by decide)
  rw [mul_pow, ← pow_mul] at hw
  have hscale : (8 : ℤ)^5 * 2^(4*n) ≤ 2^(n*5) := by
    rw [show (8 : ℤ)^5 = 2^15 by decide, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ha (by positivity)).trans hscale)) hw

private theorem rounding_factor : (2 : ℝ)^((11 : ℝ)/10) ≤ 3 := by
  calc
    (2 : ℝ)^((11 : ℝ)/10) = ((2 : ℝ)^11)^((1 : ℝ)/10) := by
      rw [← Real.rpow_natCast (2 : ℝ) 11, ← Real.rpow_mul (by norm_num)]
      norm_num
    _ ≤ ((3 : ℝ)^10)^((1 : ℝ)/10) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    _ = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
      norm_num

private theorem modular_rate {n q : ℕ} (hq : (q : ℤ)^5 ≤ (2 : ℤ)^(20+4*n)) :
    (q : ℝ)^((11 : ℝ)/40) ≤ 3*(2 : ℝ)^((11 : ℝ)*n/50) := by
  have bound : (q : ℝ)^5 ≤ (2 : ℝ)^(20+4*n) := by exact_mod_cast hq
  calc
    (q : ℝ)^((11 : ℝ)/40) = ((q : ℝ)^5)^((11 : ℝ)/200) := by
      rw [← Real.rpow_natCast (q : ℝ) 5, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ ((2 : ℝ)^(20+4*n))^((11 : ℝ)/200) :=
      Real.rpow_le_rpow (by positivity) bound (by norm_num)
    _ = (2 : ℝ)^((11 : ℝ)/10) * (2 : ℝ)^((11 : ℝ)*n/50) := by
      rw [← Real.rpow_natCast (2 : ℝ) (20+4*n), ← Real.rpow_mul (by norm_num)]
      push_cast
      rw [show (20 + 4*(n : ℝ)) * (11 / 200) = 11/10 + 11*n/50 by ring,
        Real.rpow_add (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_right rounding_factor (by positivity)

private theorem below_scale {n q : ℕ} {a : ℤ}
    (qlt : (q : ℤ) < 16*a) (near : a^5 ≤ (2 : ℤ)^(4*n)) :
    (q : ℝ)^((11 : ℝ)/40) ≤ 3*(2 : ℝ)^((11 : ℝ)*n/50) := by
  apply modular_rate
  calc
    (q : ℤ)^5 ≤ (16 * a)^5 :=
      pow_le_pow_left₀ (by positivity) qlt.le _
    _ = (16 : ℤ)^5 * (a)^5 := mul_pow ..
    _ ≤ (16 : ℤ)^5 * (2 : ℤ)^(4*n) := mul_le_mul_of_nonneg_left near (by positivity)
    _ = (2 : ℤ)^(20+4*n) := by rw [show (16 : ℤ)^5 = 2^20 by decide, pow_add]


/-- The actual, counted modular key and original-index decoder used near
`1, 2, 4, …`. Both are computed from the weights. -/
def plan {n : ℕ} (a : Fin n → ℕ) (promise : total a+1 < 2^n)
    (hn : 15 ≤ n) (near : (distance (weights (sorted a) n))^5 ≤ (2 : ℤ)^(4*n)) :=
  IntegerSmallPlan.make a promise (small_distance _ hn near)

/-- The modular budget and the ordinary setup cost after sorting and
computing the distance. The plan carries the correctness and linear cost
of its decoder on the original indices. -/
theorem plan_resources {n : ℕ} (a : Fin n → ℕ) (promise : total a+1 < 2^n)
    (hn : 15 ≤ n) (near : (distance (weights (sorted a) n))^5 ≤ (2 : ℤ)^(4*n)) :
    let p := plan a promise hn near
    (p.key.q : ℝ)^((11 : ℝ)/40) ≤ 3*(2 : ℝ)^((11 : ℝ)*n/50) ∧
      IntegerSmallPlan.prepareWork a promise (small_distance _ hn near) ≤ 19*n+27 := by
  let p := plan a promise hn near
  have qlt : (p.key.q : ℤ) < 16 * distance (weights (sorted a) n) :=
    (show (p.key.q : ℤ) < (2 : ℤ)^p.m by exact_mod_cast p.key.fits).trans p.upper
  exact ⟨below_scale qlt near, IntegerSmallPlan.prepareWork_le ..⟩

/-- Work of constructing the concrete near-case key after the input
has been sorted and its deviation measured. -/
def setup {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (hn : 15≤n)
    (near : distance (weights (sorted a) n)^5≤(2:ℤ)^(4*n)) :=
  IntegerSmallPlan.prepareWork a promise (small_distance _ hn near)

theorem setup_bound {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) (hn : 15≤n)
    (near : distance (weights (sorted a) n)^5≤(2:ℤ)^(4*n)) : setup a promise hn near≤19*n+27 :=
  (plan_resources a promise hn near).2

/-- At distance at most `2^(4n/5)`, the modular subproblem has rate at
most `3 · 2^(11n/50)` and every modular witness lifts to the original input.
The condition `15 ≤ n` is the point at which the structural reduction applies. -/
theorem near_modulus {n : ℕ} (a : Fin n → ℕ) (promise : total a+1 < 2^n)
    (hn : 15 ≤ n) (near : (distance (weights (sorted a) n))^5 ≤ (2 : ℤ)^(4*n)) :
    ∃ l ≤ n, ∃ q : ℕ, 0 < q ∧ q < 2^l ∧
      (q : ℝ)^((11 : ℝ)/40) ≤ 3*(2 : ℝ)^((11 : ℝ)*n/50) ∧
      ∃ lift : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n),
        ∀ s t, s ≠ t → value (weights (sorted a) l) s % q = value (weights (sorted a) l) t % q →
        (lift s t).1 ≠ (lift s t).2 ∧ value a (lift s t).1 = value a (lift s t).2 := by
  obtain ⟨l, hl, q, lift, _, large, positive, fit, _, sound⟩ :=
    from_input a promise (small_distance _ hn near)
  have qlt : (q : ℤ) < 16 * distance (weights (sorted a) n) :=
    (show (q : ℤ) < (2 : ℤ)^l by exact_mod_cast fit).trans large
  exact ⟨l, hl, q, positive, fit, below_scale qlt near, lift, sound⟩

end PESS.QRACMNear
