import Likelihood

/-! Integer enclosures for 1 - ln(a/b). Each Taylor term is rounded
down after multiplying by 10^11. The error allowance also covers the
geometric remainder at 1/3. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace LogCertificate

def S : ℕ := 100000000000

def part (a b i : ℕ) :=
  (2*S*(a-b)^(2*i+1)) / ((2*i+1)*(a+b)^(2*i+1))

def lower (a b : ℕ) := ∑ i ∈ range 10, part a b i

def depth (a b : ℕ) := if a < b then (b / a).log2 + 1 else 0

def up (a b : ℕ) :=
  S + depth a b * 69314718100 - lower (a*2^(depth a b)) b

def ok (a b : ℕ) : Prop :=
  0 < b ∧ b ≤ a * 2^(depth a b) ∧ a * 2^(depth a b) ≤ 2*b ∧
  lower (a*2^(depth a b)) b ≤ S

instance (a b : ℕ) : Decidable (ok a b) := by unfold ok; infer_instance

private theorem floor_bounds (u v : ℕ) (hv : 0 < v) :
    (↑(u/v) : ℝ) ≤ (u : ℝ) / v ∧ (u : ℝ) / v ≤ (↑(u/v) : ℝ) + 1 := by
  constructor
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hv)]
    exact_mod_cast Nat.div_mul_le_self u v
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hv)]
    have h : u ≤ (u / v + 1) * v := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
      |>.le
    exact_mod_cast h

private theorem lower_bounds (a b : ℕ) (hb : 0 < b) (h : b ≤ a) (hh : a ≤ 2*b) :
    (lower a b : ℝ) ≤ S * Real.log (a / (b : ℝ)) ∧
      S * Real.log (a / (b : ℝ)) ≤ (lower a b : ℝ) + 40 := by
  let t := ((a : ℝ) - b) / (a + (b : ℝ))
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (hb.trans_le h)
  have he : (b : ℝ) ≤ a := by exact_mod_cast h
  have he' : (a : ℝ) ≤ 2*b := by exact_mod_cast hh
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr he) (by positivity)
  have hx : t ≤ 1/3 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hx' : t < 1 := by linarith
  have hr : (1+t)/(1-t) = a/(b : ℝ) := by
    rw [div_eq_div_iff (by linarith : 1-t ≠ 0) hb'.ne']
    unfold t
    field_simp
    ring
  let F (i : ℕ) := t^(2*i+1) / (2*(i : ℝ)+1)
  have hp (i : ℕ) : (part a b i : ℝ) ≤ 2*S*F i ∧ 2*S*F i ≤ (part a b i : ℝ) + 1 := by
    have hu := floor_bounds (2*S*(a-b)^(2*i+1)) ((2*i+1)*(a+b)^(2*i+1)) (by positivity)
    have hEq : 2*(S:ℝ)*F i = ((↑(2*S*(a-b)^(2*i+1) : ℕ) : ℝ)) /
        (↑((2*i+1)*(a+b)^(2*i+1) : ℕ) : ℝ) := by
      unfold F t
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h, Nat.cast_one]
      rw [div_pow]
      field_simp
    rw [hEq]
    exact hu
  have h₁ := sum_le_sum (s := range 10) (fun i _ => (hp i).1)
  have h₂ := sum_le_sum (s := range 10) (fun i _ => (hp i).2)
  rw [← mul_sum, ← Nat.cast_sum] at h₁
  rw [← mul_sum, sum_add_distrib, ← Nat.cast_sum, sum_const, card_range, nsmul_eq_mul] at h₂
  have ha := Real.sum_range_le_log_div ht hx' 10
  have hc := Real.sum_range_sub_log_div_le (show |t| < 1 by rw [abs_of_nonneg ht]; exact hx') 10
  rw [hr] at ha
  rw [hr, abs_of_nonneg ht] at hc
  have hu : t ^ (2*10+1) / (1 - t^2) ≤ 1/8000000000 := by
    have ht2 := pow_le_pow_left₀ ht hx 2
    rw [div_le_iff₀ (by linarith : 0 < 1 - t^2)]
    linarith [pow_le_pow_left₀ ht hx 21]
  have h₃ := (abs_le.mp hc).2.trans hu
  change _ ≤ (2:ℝ)*S*∑ i ∈ range 10, F i at h₁
  unfold F at h₁ h₂
  unfold lower S
  unfold S at h₁ h₂
  push_cast at *
  constructor <;> linarith

theorem enclosure (a b : ℕ) (h : ok a b) :
    (up a b : ℝ) - (100*depth a b + 40 : ℝ) ≤
      S * (1 - Real.log ((a : ℝ) / b)) ∧
    S * (1 - Real.log ((a : ℝ) / b)) ≤ (up a b : ℝ) := by
  obtain ⟨hb, hl, hh, hs⟩ := h
  have ha : 0 < a := Nat.pos_of_ne_zero (fun ha => by simp [ha] at hl; omega)
  have he := lower_bounds _ _ hb hl hh
  have hrew : Real.log ((↑(a * 2 ^ depth a b) : ℝ) / b) =
      Real.log ((a : ℝ) / b) + depth a b * Real.log 2 := by
    push_cast
    rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [hrew] at he
  unfold up
  rw [Nat.cast_sub (hs.trans (Nat.le_add_right _ _))]
  have h1 := mul_le_mul_of_nonneg_left log_two_bounds.1
    (show (0:ℝ) ≤ depth a b by positivity)
  have h2 := mul_le_mul_of_nonneg_left log_two_bounds.2
    (show (0:ℝ) ≤ depth a b by positivity)
  unfold S at *
  push_cast at *
  constructor <;> linarith

set_option pp.fullNames true
#print axioms enclosure

end LogCertificate

end
end PESS.ClassicalBridge.Matrices.Typical
