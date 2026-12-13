import MarginalLaw
import LogCertificate

/-! Exact integer comparisons for the block-sum and suffix information. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

open LogCertificate

def denominatorT := 4 * D 16 0 * D 16 1

def numeratorT (n : ℕ) (d : ℤ) :=
  (2 * D 16 1 * D (16-n) (-d) + (D (16-n) (1-d) + D (16-n) (-1-d)) * D 16 0) * 2000^n

def argA (t : Bool) (n : ℕ) (d : ℤ) := if t then numeratorT n d else D n d
def argB (t : Bool) (n : ℕ) := if t then denominatorT else 2000^n

def down (a b : ℕ) := up a b - (100*depth a b + 40)

def term (g : ℕ → ℕ → ℕ) (t : Bool) (n : ℕ) (d : ℤ) :=
  let w := D n d * numeratorT n d
  if w = 0 then 0 else w * g (argA t n d) (argB t n)

def cert (t : Bool) (n l u : ℕ) : Prop :=
  (∀ d ∈ Icc (-(n : ℤ)) n, D n d * numeratorT n d ≠ 0 →
    ok (argA t n d) (argB t n) ∧
      100*depth (argA t n d) (argB t n) + 40 ≤ up (argA t n d) (argB t n)) ∧
  l * (100 * 2000^n * denominatorT) ≤ ∑ d ∈ Icc (-(n : ℤ)) n, term down t n d ∧
  (∑ d ∈ Icc (-(n : ℤ)) n, term up t n d) ≤ u * (100 * 2000^n * denominatorT)

instance (t : Bool) (n l u : ℕ) : Decidable (cert t n l u) := by
  unfold cert
  infer_instance

theorem certP1 : cert false 1 1268961667 1268961670 := by decide +kernel
theorem certT1 : cert true 1 998615801 998615802 := by decide +kernel
theorem certP2 : cert false 2 1439628413 1439628416 := by decide +kernel
theorem certT2 : cert true 2 996702723 996702724 := by decide +kernel
theorem certP4 : cert false 4 1675842508 1675842511 := by decide +kernel
theorem certT4 : cert true 4 991097879 991097880 := by decide +kernel
theorem certP8 : cert false 8 1951849798 1951849801 := by decide +kernel
theorem certT8 : cert true 8 970829073 970829075 := by decide +kernel
theorem certP15 : cert false 15 2178489563 2178489567 := by decide +kernel
theorem certP16 : cert false 16 2197737076 2197737080 := by decide +kernel

private theorem tail_identity (x y z a b M R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < M) (hr : 0 < R) :
    x / (M/R) * (ternary 0 / (a/M)) +
    y / (M/R) * (ternary 1 / (b/M)) +
    z / (M/R) * (ternary (-1) / (b/M)) =
      (2*b*x + (y+z)*a)*R / (4*a*b) := by
  norm_num [ternary]
  field_simp
  ring

theorem tail_fraction (n : ℕ) (d : ℤ) (hn : n ≤ 16) (hd : d ∈ Icc (-(n : ℤ)) n) :
    tail n d = (numeratorT n d : ℝ) / denominatorT := by
  rw [mem_Icc] at hd
  rw [tail_formula, convolution (16-n) (-d) (by omega) (by omega),
    convolution (16-n) (1-d) (by omega) (by omega),
    convolution (16-n) (-1-d) (by omega) (by omega)]
  have he : (2000 : ℝ) ^ (16-n) = 2000^16 / 2000^n := by
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  have hx : (0 : ℝ) < D 16 0 := Nat.cast_pos.mpr (by decide +kernel)
  have hy : (0 : ℝ) < D 16 1 := Nat.cast_pos.mpr (by decide +kernel)
  unfold bias numeratorT denominatorT
  rw [base_total_weight 0 (by decide), base_total_weight 1 (by decide),
    base_total_weight (-1) (by decide), he]
  change ((D (16-n) (-d) : ℝ) / (2000^16 / 2000^n)) * (ternary 0 / ((D 16 0 : ℝ) / 2000^16)) +
    ((D (16-n) (1-d) : ℝ) / (2000^16 / 2000^n)) * (ternary 1 / ((D 16 1 : ℝ) / 2000^16)) +
    ((D (16-n) (-1-d) : ℝ) / (2000^16 / 2000^n)) * (ternary (-1) / ((D 16 1 : ℝ) / 2000^16)) = _
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  exact tail_identity _ _ _ _ _ _ _ hx hy (by positivity) (by positivity)

private theorem piece_aux (a b x : ℕ) (p : ℝ) (hp : p = (a:ℝ) / b)
    (h : x ≠ 0 → ok a b ∧ 100 * depth a b + 40 ≤ up a b) :
    (↑(if x = 0 then 0 else x * down a b : ℕ) : ℝ) ≤
      (x:ℝ) * (S * (1 - Real.log p)) ∧
    (x:ℝ) * (S * (1 - Real.log p)) ≤ (↑(if x = 0 then 0 else x * up a b : ℕ) : ℝ) := by
  by_cases hw : x = 0
  · simp [hw]
  have hs := h hw
  have hm := enclosure a b hs.1
  simp only [ite_eq_right hw, hp, Nat.cast_mul, down, Nat.cast_sub hs.2,
    Nat.cast_add, Nat.cast_ofNat]
  constructor
  · exact mul_le_mul_of_nonneg_left hm.1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hm.2 (by positivity)

private theorem factor_eq (t : Bool) (n : ℕ) (hn : n ≤ 16)
    (d : ℤ) (hd : d ∈ Icc (-(n : ℤ)) n) :
    factor t n d = (argA t n d:ℝ) / (argB t n:ℝ) := by
  cases t
  · simp only [factor, argA, argB, Bool.false_eq_true, ite_false, Nat.cast_pow, Nat.cast_ofNat]
    exact convolution n d hn (by rw [mem_Icc] at hd; omega)
  · simp only [factor, argA, argB, ite_true]
    exact tail_fraction n d hn hd

private theorem term_bounds (t : Bool) (n l u : ℕ) (hn : n ≤ 16) (h : cert t n l u)
    (d : ℤ) (hd : d ∈ Icc (-(n : ℤ)) n) :
    let x := (D n d * numeratorT n d : ℕ)
    (term down t n d : ℝ) ≤ (x:ℝ) * (S * (1 - Real.log (factor t n d))) ∧
      (x:ℝ) * (S * (1 - Real.log (factor t n d))) ≤ (term up t n d : ℝ) := by
  exact piece_aux (argA t n d) (argB t n) (D n d * numeratorT n d) (factor t n d)
    (factor_eq t n hn d hd) (h.1 d hd)

theorem cert_bounds (t : Bool) (n l u : ℕ) (hn : n ≤ 16) (h : cert t n l u) :
    (l : ℝ) / 1000000000 - 1 ≤ info t n ∧ info t n ≤ (u : ℝ) / 1000000000 - 1 := by
  let B : ℝ := 2000^n * denominatorT
  have hb : 0 < B := by
    have hh : (0 : ℝ) < denominatorT := Nat.cast_pos.mpr (by decide +kernel)
    unfold B
    positivity
  have hs : ∑ d ∈ Icc (-(n : ℤ)) n, blockLaw n d = 1 := by
    simpa [average, law_total] using (sum_average hn 0 (fun _ => 1)).symm
  have ht (d : ℤ) (hd : d ∈ Icc (-(n : ℤ)) n) :
      ((D n d * numeratorT n d : ℕ) : ℝ) = B * blockLaw n d := by
    rw [blockLaw, tail_fraction n d hn hd, convolution n d hn (by rw [mem_Icc] at hd; omega)]
    have hh : (0 : ℝ) < denominatorT := Nat.cast_pos.mpr (by decide +kernel)
    unfold B
    push_cast
    field_simp
  have he : ∑ d ∈ Icc (-(n : ℤ)) n,
        ((D n d * numeratorT n d : ℕ) : ℝ) * (S * (1 - Real.log (factor t n d))) =
      B * S * (1 + info t n) := by
    unfold info
    conv_rhs => rw [← sub_eq_add_neg, ← hs, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    rw [ht d hd]
    ring
  have hl := sum_le_sum (s := Icc (-(n : ℤ)) n) (fun d hd => (term_bounds t n l u hn h d hd).1)
  have hu := sum_le_sum (s := Icc (-(n : ℤ)) n) (fun d hd => (term_bounds t n l u hn h d hd).2)
  rw [he, ← Nat.cast_sum] at hl hu
  have ha := (Nat.cast_le (α := ℝ)).mpr h.2.1
  have hz := (Nat.cast_le (α := ℝ)).mpr h.2.2
  have h₁ := ha.trans hl
  have h₂ := hu.trans hz
  have heq : ((100 * 2000^n * denominatorT : ℕ) : ℝ) = 100 * B := by
    unfold B
    push_cast
    ring
  rw [Nat.cast_mul, heq, S] at h₁ h₂
  push_cast at h₁ h₂
  constructor <;> apply le_of_mul_le_mul_left _ hb <;> linarith

set_option pp.fullNames true
#print axioms cert_bounds
#print axioms tail_fraction

end
end PESS.ClassicalBridge.Matrices.Typical
