import Width
import SixteenBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rate estimates for the two pair contributions

The rank loss is charged in units of 1/100000 bits. The single bound for
exceptional pairs uses only the smallest positive gap. Constants depend on
the fixed primes, never on a rank, a fibre or a box location.
-/

namespace PESS.ClassicalBridge.Parameters
open ClassicalMass Filter Topology
noncomputable section
set_option maxHeartbeats 350000
set_option exponentiation.threshold 100001

variable {P : Params} {p₀ p₁ p₂ p₃ m : ℕ}

private def growth (m u : ℕ) := (2:ℝ) ^ ((u:ℝ) / 100000 * m)
private def decay := (2:ℝ) ^ (-(31 / 100000 : ℝ))

private theorem growth_pos (m u : ℕ) : 0 < growth m u := by unfold growth; positivity

private theorem growth_add (m u v : ℕ) :
    growth m (u+v) = growth m u * growth m v := by
  simp only [growth, Nat.cast_add, add_div, add_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]

private theorem growth_mul (m u v : ℕ) :
    growth m (u*v) = growth m u ^ v := by
  unfold growth
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  ring

private theorem growth_pow (m u : ℕ) :
    growth m u ^ 100000 = (2:ℝ) ^ (u*m) := by
  unfold growth
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast _ (u*m)]
  congr 1
  push_cast
  ring

private theorem growth_population (m : ℕ) : growth m 100000 = (population m : ℝ) := by
  unfold growth population
  norm_num [Real.rpow_natCast]

private theorem raw_rate {x u m : ℕ} (h : x^100000 ≤ 2^(u*m)) :
    (x:ℝ) ≤ growth m u := by
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg x) (growth_pos _ _).le
    (by decide : 100000 ≠ 0)).mp
  rw [growth_pow]
  exact_mod_cast h

private theorem prime_rate {p r a i : ℕ} (h : chosen p r m a) (hi : i ≤ 16) :
    (a:ℝ)^i ≤ ((p:ℝ)+1)^16 * growth m (r*i) := by
  obtain ⟨k, rfl, hk, _⟩ := h
  have ha : ((p^(k+1):ℕ):ℝ) ≤ ((p:ℝ)+1) * growth m r := by
    rw [pow_succ', Nat.cast_mul]
    exact mul_le_mul (by linarith) (raw_rate hk.le) (by positivity) (by positivity)
  rw [growth_mul]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ha i).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hi)
    (pow_nonneg (growth_pos _ _).le _)

private def factor (p₀ p₁ p₂ p₃ : ℕ) :=
  ((p₀:ℝ)+1)^16 * ((p₁:ℝ)+1)^16 * ((p₂:ℝ)+1)^16 * ((p₃:ℝ)+1)^16

private theorem factor_pos (a b c d : ℕ) : 0 < factor a b c d := by
  unfold factor
  positivity

private theorem product_rate (h : Sizes P p₀ p₁ p₂ p₃ m)
    (i j k l : ℕ) (hi : i ≤ 16) (hj : j ≤ 16) (hk : k ≤ 16) (hl : l ≤ 16) :
    (P.a:ℝ)^i * (P.b:ℝ)^j * (P.c:ℝ)^k * (P.d:ℝ)^l ≤
      factor p₀ p₁ p₂ p₃ * growth m (18624*i + 19980*j + 19828*k + 19315*l) := by
  have h₀ := prime_rate h.level0 hi
  have h₁ := prime_rate h.level1 hj
  have h₂ := prime_rate h.level2 hk
  have h₃ := prime_rate h.level3 hl
  have hab := mul_le_mul h₀ h₁ (by positivity) ((by positivity : 0 ≤ (P.a:ℝ)^i).trans h₀)
  have hc := mul_le_mul hab h₂ (by positivity) ((by positivity : 0 ≤ (P.a:ℝ)^i * (P.b:ℝ)^j).trans hab)
  refine (mul_le_mul hc h₃ (by positivity)
    ((by positivity : 0 ≤ (P.a:ℝ)^i * (P.b:ℝ)^j * (P.c:ℝ)^k).trans hc)).trans ?_
  rw [growth_add,growth_add,growth_add,factor]
  exact le_of_eq (by ac_rfl)

private theorem loss_gap {n g : ℕ} (h : n + 31 ≤ g) :
    growth m n * (2:ℝ)^(-((g:ℝ)/100000) * m) ≤ decay^m := by
  rw [growth, decay, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← add_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : (n:ℝ) + 31 ≤ g := by exact_mod_cast h
  linarith

private theorem poly_decay (k : ℕ) (C : ℝ) :
    Tendsto (fun m : ℕ => C * ((m:ℝ)+6)^k * decay^m) atTop (𝓝 0) := by
  have h : 0 < decay := by unfold decay; positivity
  have hd : decay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have H := (((tendsto_pow_const_mul_const_pow_of_lt_one k h.le hd).comp
    (tendsto_add_atTop_nat 6)).div_const (decay^6)).const_mul C
  simp only [zero_div, mul_zero] at H
  refine H.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne')]


private theorem type_rate (F N D : ℕ)
    (hN : N^100000 ≤ ((((m+1)^D)^100000)^16) * 2^(F*m)) :
    (N:ℝ) ≤ ((m:ℝ)+6)^(D*16) * growth m F := by
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg N)
    (mul_nonneg (by positivity) (growth_pos _ _).le) (by decide : 100000 ≠ 0)).mp
  rw [mul_pow, growth_pow]
  have ha : N^100000 ≤ ((m+6)^(D*16))^100000 * 2^(F*m) := by
    refine hN.trans (Nat.mul_le_mul_right _ ?_)
    rw [← pow_mul, Nat.mul_comm 100000 16, pow_mul _ 16 100000, ← pow_mul _ D 16]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _
  exact_mod_cast ha

private theorem width_ratio (h : Sizes P p₀ p₁ p₂ p₃ m) :
    (population m : ℝ) / P.U ≤ 2 * ((m:ℝ)+6)^4 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P.U))).mpr
  rw [mul_right_comm]
  exact population_le_width h.prefix_width

private theorem scale_identity (b : Fin 2) (n g L U y : ℝ) :
    n * y * (2 * g / U^(2-b.val) * (20 * L)^2) =
      800 * (L/U)^(2-b.val) * (n * g * L^b.val * y) := by
  rw [div_pow, mul_pow, show L^2 = L^(2-b.val) * L^b.val by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  ring

private def errorD (D p₀ p₁ p₂ p₃ m : ℕ) :=
  3200 * factor p₀ p₁ p₂ p₃ * ((m:ℝ)+6)^(8+D*16) * decay^m

private theorem rateD (D : ℕ) (h : Sizes P p₀ p₁ p₂ p₃ m) (b : Fin 2)
    (r₀ r₁ r₂ r₃ F N : ℕ)
    (h₀ : r₀ ≤ 16) (h₁ : r₁ ≤ 16) (h₂ : r₂ ≤ 16) (h₃ : r₃ ≤ 16)
    (hN : N^100000 ≤ ((((m+1)^D)^100000)^16) * 2^(F*m))
    (hg : SixteenBudget.num b.val r₀ r₁ r₂ r₃ + F + 31 ≤ 598050) :
    (N:ℝ) * (2:ℝ)^(-(598050/100000:ℝ)*m) *
      (2 * ((P.a:ℝ)^(r₀-b.val) * (P.b:ℝ)^(r₁-b.val) *
        (P.c:ℝ)^(r₂-b.val) * (P.d:ℝ)^(r₃-b.val)) / (P.U:ℝ)^(2-b.val) *
        (20 * (population m : ℝ))^2) ≤ errorD D p₀ p₁ p₂ p₃ m := by
  let t := (m:ℝ)+6
  let A := factor p₀ p₁ p₂ p₃
  let G := 18624*(r₀-b.val) + 19980*(r₁-b.val) + 19828*(r₂-b.val) + 19315*(r₃-b.val)
  let y := (2:ℝ)^(-(598050/100000:ℝ)*m)
  have ht : 1 ≤ t := by unfold t; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hA := factor_pos p₀ p₁ p₂ p₃
  have hw : ((population m:ℝ) / P.U)^(2-b.val) ≤ (2*t^4)^2 := by
    refine (pow_le_pow_left₀ (by positivity) (width_ratio h) (2-b.val)).trans ?_
    apply pow_le_pow_right₀ _ (by omega)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ht)
  have hp := product_rate h (r₀-b.val) (r₁-b.val) (r₂-b.val) (r₃-b.val)
    (by omega) (by omega) (by omega) (by omega)
  have hn := type_rate F N D hN
  have hng := mul_le_mul hn hp (by positivity) ((Nat.cast_nonneg _).trans hn)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hng (pow_nonneg (Nat.cast_nonneg (population m)) b.val))
    (show 0 ≤ y by unfold y; positivity)
  have hgap : growth m (F + G + 100000*b.val) * y ≤ decay^m := by
    have H := loss_gap (m:=m) (g:=598050) (n:=F + G + 100000*b.val)
      (by unfold SixteenBudget.num at hg; unfold G; omega)
    simpa only [y, Nat.cast_ofNat] using H
  rw [growth_add, growth_add, growth_mul, growth_population] at hgap
  rw [scale_identity b]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 800))
    hmul (by positivity) (by positivity)).trans ?_
  calc
    _ = 3200 * A * t^(8+D*16) *
        (growth m F * growth m G * (population m:ℝ)^b.val * y) := by
      change 800 * (2*t^4)^2 * (t^(D*16) * growth m F * (A * growth m G) *
        (population m:ℝ)^b.val * y) = _
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (mul_nonneg (by norm_num) hA.le) (pow_nonneg (by linarith) _))

def exceptionalError := errorD ((Fintype.card Column)^2)

theorem exceptional_limit (p₀ p₁ p₂ p₃ : ℕ) :
    Tendsto (exceptionalError p₀ p₁ p₂ p₃) atTop (𝓝 0) :=
  poly_decay (8 + ((Fintype.card Column)^2)*16) _

theorem exceptional_rate (h : Sizes P p₀ p₁ p₂ p₃ m) (b : Fin 2)
    (r₀ r₁ r₂ r₃ F N : ℕ)
    (h₀ : r₀ ≤ 16) (h₁ : r₁ ≤ 16) (h₂ : r₂ ≤ 16) (h₃ : r₃ ≤ 16)
    (hN : N^100000 ≤ ((((m+1)^((Fintype.card Column)^2))^100000)^16) * 2^(F*m))
    (hg : SixteenBudget.num b.val r₀ r₁ r₂ r₃ + F + 31 ≤ 598050) :
    (N:ℝ) * (2:ℝ)^(-(598050/100000:ℝ)*m) *
      (2 * ((P.a:ℝ)^(r₀-b.val) * (P.b:ℝ)^(r₁-b.val) *
        (P.c:ℝ)^(r₂-b.val) * (P.d:ℝ)^(r₃-b.val)) / (P.U:ℝ)^(2-b.val) *
        (20 * (population m : ℝ))^2) ≤ exceptionalError p₀ p₁ p₂ p₃ m :=
  rateD ((Fintype.card Column)^2) h b r₀ r₁ r₂ r₃ F N h₀ h₁ h₂ h₃ hN hg

/-! ## The boundary-cell term from regular pairs -/

def regularError (p₀ p₁ p₂ p₃ : ℕ) (C : ℝ) (m : ℕ) :=
  12800 * C * factor p₀ p₁ p₂ p₃ * ((m:ℝ)+6)^13 * decay^m

theorem regular_limit (p₀ p₁ p₂ p₃ : ℕ) (C : ℝ) :
    Tendsto (regularError p₀ p₁ p₂ p₃ C) atTop (𝓝 0) :=
  poly_decay _ _

private theorem regular_gap (m : ℕ) :
    growth m 77747 / (population m : ℝ) ≤ decay^m := by
  rw [← growth_population, growth, growth, decay,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), ← sub_mul,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

private theorem regular_identity (a b c d t C L U : ℝ) (hL : 0 < L) :
    4*C*t*a*b*c*d / U^3 * (20 * L)^2 =
    1600*C*t * ((a*b*c*d)/L) * (L/U)^3 := by
  rw [div_pow]
  field_simp
  ring

theorem regular_rate (h : Sizes P p₀ p₁ p₂ p₃ m) (C : ℝ) (hc : 0 ≤ C) :
    4 * C * (m:ℝ) * P.a * P.b * P.c * P.d / (P.U:ℝ)^3 *
      (20 * (population m:ℝ))^2 ≤ regularError p₀ p₁ p₂ p₃ C m := by
  have hp : (P.a:ℝ) * P.b * P.c * P.d ≤ factor p₀ p₁ p₂ p₃ * growth m 77747 := by
    simpa only [pow_one] using product_rate h 1 1 1 1 (by decide)
      (by decide) (by decide) (by decide)
  have hl : 0 < (population m:ℝ) := by unfold population; positivity
  have hd : (P.a:ℝ) * P.b * P.c * P.d / (population m:ℝ) ≤
      factor p₀ p₁ p₂ p₃ * decay^m := by
    refine (div_le_div_of_nonneg_right hp hl.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (regular_gap m) (factor_pos _ _ _ _).le
  have H := mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith : (m:ℝ) ≤ m+6) (by positivity : 0 ≤ 1600*C))
    hd (by positivity) (by positivity)
  have hA := factor_pos p₀ p₁ p₂ p₃
  have hdec : 0 < decay := by unfold decay; positivity
  have hh := mul_le_mul H (pow_le_pow_left₀ (by positivity) (width_ratio h) 3)
    (by positivity) (by positivity)
  rw [regular_identity _ _ _ _ _ _ _ _ hl]
  refine hh.trans (le_of_eq ?_)
  unfold regularError
  ring

theorem exceptional_nonneg (p₀ p₁ p₂ p₃ m : ℕ) :
    0 ≤ exceptionalError p₀ p₁ p₂ p₃ m := by
  unfold exceptionalError errorD factor decay
  positivity

theorem regular_nonneg (p₀ p₁ p₂ p₃ : ℕ) (C : ℝ) (hc : 0 ≤ C) (m : ℕ) :
    0 ≤ regularError p₀ p₁ p₂ p₃ C m := by
  unfold regularError factor decay
  positivity

set_option pp.fullNames true
#print axioms exceptional_nonneg
#print axioms regular_nonneg
#print axioms exceptional_rate
#print axioms exceptional_limit
#print axioms regular_rate
#print axioms regular_limit

end
end PESS.ClassicalBridge.Parameters
