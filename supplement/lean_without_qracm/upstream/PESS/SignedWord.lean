module

public import PESS.AIGArithmetic

@[expose] public section

/-!+# Signed integer arithmetic using finite unsigned word operations

Addition, subtraction, and multiplication preserve two's-complement encodings
without a range premise. Sign tests and positive-denominator floor division
are proved under explicit signed input and unsigned denominator bounds.
-/

namespace PESS.SignedWord

def Fits (w : ℕ) (z : ℤ) : Prop := -(2 : ℤ) ^ (w - 1) ≤ z ∧ z < (2 : ℤ) ^ (w - 1)
def encode (w : ℕ) (z : ℤ) : BitVec w := BitVec.ofInt w z

theorem decode_encode {w : ℕ} (hw : 0 < w) {z : ℤ} (hz : Fits w z) :
    (encode w z).toInt = z := BitVec.toInt_ofInt_eq_self hw hz.1 hz.2

theorem encode_add (w : ℕ) (x y : ℤ) : encode w x + encode w y = encode w (x + y) :=
  (BitVec.ofInt_add x y).symm

theorem encode_neg (w : ℕ) (x : ℤ) : -(encode w x) = encode w (-x) := BitVec.ofInt_neg.symm

theorem encode_sub (w : ℕ) (x y : ℤ) : encode w x - encode w y = encode w (x - y) := by
  rw [BitVec.sub_eq_add_neg, encode_neg, encode_add, sub_eq_add_neg]

theorem encode_mul (w : ℕ) (x y : ℤ) : encode w x * encode w y = encode w (x * y) :=
  (BitVec.ofInt_mul x y).symm

def sign {w : ℕ} (x : BitVec w) : Bool := !(x.ult (BitVec.ofNat w (2 ^ (w - 1))))

theorem half_lt {w : ℕ} (hw : 0 < w) : 2 ^ (w - 1) < (2 : ℕ) ^ w :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem sign_eq_msb {w : ℕ} (hw : 0 < w) (x : BitVec w) : sign x = x.msb := by
  have h := half_lt hw
  simp only [sign, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, BitVec.msb_eq_toNat]
  by_cases hx : x.toNat < 2 ^ (w - 1)
  · simp [hx, show ¬2 ^ (w - 1) ≤ x.toNat by omega]
  · simp [hx, show 2 ^ (w - 1) ≤ x.toNat by omega]

theorem sign_encode {w : ℕ} (hw : 0 < w) {z : ℤ} (hz : Fits w z) :
    sign (encode w z) = decide (z < 0) := by
  rw [sign_eq_msb hw, BitVec.msb_eq_toInt, decode_encode hw hz]

def less {w : ℕ} (x y : BitVec w) : Bool :=
  if sign x == sign y then x.ult y else !(x.ult y)

theorem less_eq_slt {w : ℕ} (hw : 0 < w) (x y : BitVec w) : less x y = x.slt y := by
  rw [less, sign_eq_msb hw, sign_eq_msb hw]
  by_cases h : x.msb = y.msb
  · simp [h, BitVec.slt_eq_ult_of_msb_eq h]
  · simp [h, BitVec.slt_eq_not_ult_of_msb_neq h]

theorem less_encode {w : ℕ} (hw : 0 < w) {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    less (encode w x) (encode w y) = decide (x < y) := by
  rw [less_eq_slt hw, BitVec.slt_eq_decide, decode_encode hw hx, decode_encode hw hy]

def magnitude {w : ℕ} (x : BitVec w) : BitVec w := if sign x then -x else x

theorem magnitude_encode {w : ℕ} (hw : 0 < w) {z : ℤ} (hz : Fits w z) :
    magnitude (encode w z) = BitVec.ofNat w z.natAbs := by
  rw [magnitude, sign_encode hw hz]
  by_cases hneg : z < 0
  · rw [ite_eq_left (by simpa using hneg), encode_neg]
    change encode w (-z) = encode w (z.natAbs : ℤ)
    exact congrArg (encode w) (Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)).symm
  · rw [ite_eq_right (by simpa using hneg)]
    change encode w z = encode w (z.natAbs : ℤ)
    exact congrArg (encode w) (Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ z)).symm

theorem magnitude_bound {w : ℕ} (hw : 0 < w) {z : ℤ} (hz : Fits w z) : z.natAbs < 2 ^ w := by
  have ha : (z.natAbs : ℤ) ≤ (2 : ℤ) ^ (w - 1) := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨hz.1, le_of_lt hz.2⟩
  have hb : z.natAbs ≤ (2 : ℕ) ^ (w - 1) := by exact_mod_cast ha
  exact hb.trans_lt (half_lt hw)

theorem ofNat_div {w A D : ℕ} (hA : A < 2 ^ w) (hD : D < 2 ^ w) :
    (BitVec.ofNat w A / BitVec.ofNat w D) = BitVec.ofNat w (A / D) := by
  apply BitVec.eq_of_toNat_eq
  have hq : A / D < 2 ^ w := (Nat.div_le_self A D).trans_lt hA
  simp [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hD,
    Nat.mod_eq_of_lt hq]

theorem ofNat_mod {w A D : ℕ} (hA : A < 2 ^ w) (hD : D < 2 ^ w) :
    (BitVec.ofNat w A % BitVec.ofNat w D) = BitVec.ofNat w (A % D) := by
  apply BitVec.eq_of_toNat_eq
  have hr : A % D < 2 ^ w := (Nat.mod_le A D).trans_lt hA
  simp [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hD,
    Nat.mod_eq_of_lt hr]

/-- This formula uses only unsigned division/remainder, comparison, selection,
and modular addition/subtraction. It implements floor division, including
negative numerators and exact divisibility. -/
def floorDivide {w : ℕ} (x denominator : BitVec w) : BitVec w :=
  let a := magnitude x
  let q := a / denominator
  let r := a % denominator
  if sign x then -q - (if (0#w).ult r then 1#w else 0#w) else q

theorem floorDivide_encode {w : ℕ} (hw : 0 < w) {z : ℤ} (hz : Fits w z)
    (D : ℕ) (hD : 0 < D) (hDw : D < 2 ^ w) :
    floorDivide (encode w z) (BitVec.ofNat w D) = encode w (z / D) := by
  have hA := magnitude_bound hw hz
  have hq := ofNat_div hA hDw
  have hr := ofNat_mod hA hDw
  have hrw : z.natAbs % D < 2 ^ w := (Nat.mod_le _ _).trans_lt hA
  rw [floorDivide, magnitude_encode hw hz, hq, hr, sign_encode hw hz]
  have hu : (0#w).ult (BitVec.ofNat w (z.natAbs % D)) = decide (0 < z.natAbs % D) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hrw]
  rw [hu]
  by_cases hneg : z < 0
  · rw [ite_eq_left (by simpa using hneg)]
    have hzneg : z = -(z.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos (le_of_lt hneg)
    have hformula : z / (D : ℤ) = -(z.natAbs / D : ℕ) - if z.natAbs % D = 0 then 0 else 1 := by
      conv_lhs => rw [hzneg]
      rw [Int.neg_ediv, Int.sign_eq_one_of_pos (by exact_mod_cast hD), ← Int.natCast_ediv]
      simp only [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    rw [hformula]
    by_cases hrem : z.natAbs % D = 0
    · simp only [hrem, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false, ite_true,
        sub_zero, BitVec.sub_zero]
      change -(encode w (z.natAbs / D : ℕ)) = encode w (-(z.natAbs / D : ℕ))
      exact encode_neg _ _
    · have hrempos : 0 < z.natAbs % D := by omega
      simp only [hrempos, decide_true, ite_true, hrem, ite_false]
      change -(encode w (z.natAbs / D : ℕ)) - encode w 1 = _
      rw [encode_neg, encode_sub]
  · rw [ite_eq_right (by simpa using hneg)]
    have hzpos : z = (z.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg (by omega)).symm
    have hqint : z / (D : ℤ) = (z.natAbs / D : ℕ) := by
      conv_lhs => rw [hzpos]
      exact (Int.natCast_ediv _ _).symm
    rw [hqint]
    rfl

end PESS.SignedWord
