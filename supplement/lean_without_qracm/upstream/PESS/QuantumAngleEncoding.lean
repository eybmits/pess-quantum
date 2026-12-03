module

public import PESS.QuantumAngleCircuit
public import PESS.NumericStorage

@[expose] public section

/-!
# Bounded binary encodings of the actual computed loader angles

The numerical angle is an executable signed integer divided by 2^p. A fixed
p+5-bit offset representation handles both signs. The compiled gate word
therefore needs a linear number of primitive gates and a fixed finite angle
register, with no coefficient-dependent rotation primitive.
-/

namespace PESS.QuantumAngleEncoding

open scoped BigOperators
open QuantumAmplification QuantumRotationExecution QuantumRotationDecomposition
open QuantumNumericLoader QuantumAngleCircuit RationalComplex NumericAngles NumericClipping

def width (p : ℕ) : ℕ := p + 5

def offset (p : ℕ) : ℕ := 2 ^ (p + 4)

def numerator (p : ℕ) (r : ℚ) : ℤ := ⌊r * (2 : ℚ) ^ p⌋

/-- The modulo makes the program total even on a malformed external input. -/
def encode (p : ℕ) (r : ℚ) : Word (width p) :=
  ⟨(numerator p r + offset p).toNat % 2 ^ width p, Nat.mod_lt _ (by positivity)⟩

theorem rounded_numerator (p : ℕ) (r : ℚ) :
    (RationalComplex.round p r : ℝ) = (numerator p r : ℝ) / (2 : ℝ) ^ p := by
  simp only [RationalComplex.round, numerator, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]

/-- A simple numerical bound certifies both the register fit and exact decoding. -/
theorem encode_exact (p : ℕ) (r : ℚ) (hr : |(RationalComplex.round p r : ℝ)| ≤ 8) :
    ((encode p r).val : ℝ) - offset p = (numerator p r : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hn : |(numerator p r : ℝ)| ≤ 8 * (2 : ℝ) ^ p := by
    rw [rounded_numerator, abs_div, abs_of_pos hp] at hr
    exact (div_le_iff₀ hp).mp hr
  have ho : (offset p : ℝ) = 16 * (2 : ℝ) ^ p := by
    simp only [offset, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    norm_num
    ring
  have hni : |numerator p r| < (offset p : ℤ) := by
    have hh : |(numerator p r : ℝ)| < (offset p : ℝ) := by rw [ho]; nlinarith
    exact_mod_cast hh
  have hb := abs_lt.mp hni
  have hnonneg : 0 ≤ numerator p r + (offset p : ℤ) := by omega
  have hupper : (numerator p r + (offset p : ℤ)).toNat < 2 ^ width p := by
    have he : 2 ^ width p = 2 * offset p := by unfold width offset; rw [show p + 5 = (p + 4) + 1 by omega, pow_succ]; omega
    rw [he]
    have hz : ((numerator p r + (offset p : ℤ)).toNat : ℤ) = numerator p r + offset p := Int.toNat_of_nonneg hnonneg
    omega
  have hz : ((encode p r).val : ℤ) = numerator p r + offset p := by
    simp only [encode, Nat.mod_eq_of_lt hupper, Int.toNat_of_nonneg hnonneg]
  have hz' : ((encode p r).val : ℝ) = (numerator p r : ℝ) + offset p := by exact_mod_cast hz
  rw [hz']
  ring

theorem encode_decodes (p : ℕ) (r : ℚ) (hr : |(RationalComplex.round p r : ℝ)| ≤ 8) :
    (((encode p r).val : ℝ) - offset p) / (2 : ℝ) ^ p = RationalComplex.round p r := by
  rw [encode_exact p r hr, rounded_numerator]

/-- Both exact angles lie in a small interval; no polar-phase singularity occurs. -/
theorem exact_angle_bounds (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |alpha (value x)| ≤ 1 / 2 ∧ |beta (value x)| ≤ 1 := by
  have h := arctangent_inputs (value x) (NumericAngles.value_bound x hx)
  have ha := arctan_lipschitz ((value x).re / (AmplitudeLoading.remaining (value x) + verticalComplement (value x))) 0
  have hb := arctan_lipschitz ((value x).im / (1 + verticalComplement (value x))) 0
  simp only [Real.arctan_zero, sub_zero] at ha hb
  constructor
  · exact ha.trans h.1
  · unfold beta
    rw [abs_neg, abs_mul]
    norm_num
    linarith [hb.trans h.2]

theorem dyadic_angle_bounds (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(alphaDyadic p x : ℝ)| ≤ 8 ∧ |(betaDyadic p x : ℝ)| ≤ 8 := by
  obtain ⟨ha, hb⟩ := exact_angle_bounds x hx
  have hδ : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hα := alphaDyadic_error p x hx
  have hβ := betaDyadic_error p x hx
  have hta := abs_sub_le (alphaDyadic p x : ℝ) (alpha (value x)) 0
  have htb := abs_sub_le (betaDyadic p x : ℝ) (beta (value x)) 0
  simp only [sub_zero] at hta htb
  constructor <;> nlinarith

def alphaWord (p : ℕ) (x : Number) : Word (width p) := encode p (alphaApprox p x)
def betaWord (p : ℕ) (x : Number) : Word (width p) := encode p (betaApprox p x)

theorem alphaWord_decodes (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    (((alphaWord p x).val : ℝ) - offset p) / (2 : ℝ) ^ p = alphaDyadic p x :=
  encode_decodes p (alphaApprox p x) (dyadic_angle_bounds p x hx).1

theorem betaWord_decodes (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    (((betaWord p x).val : ℝ) - offset p) / (2 : ℝ) ^ p = betaDyadic p x :=
  encode_decodes p (betaApprox p x) (dyadic_angle_bounds p x hx).2

/-- The fixed gate word uses only the precision and the rotation axis. -/
noncomputable def angleCode (p : ℕ) (axis : Bool) : List (Gate (width p)) :=
  signedCode (width p) p (offset p) axis

theorem angleCode_length (p : ℕ) (axis : Bool) :
    (angleCode p axis).length = 8 * (p + 5) + 1 := signedCode_length _ _ _ _

theorem angleCode_executes (p : ℕ) (axis : Bool) (v : State (Word (width p) × Bool)) :
    QuantumAngleCircuit.execute (angleCode p axis) v =
      controlled axis (fun x => ((x.val : ℝ) - offset p) / (2 : ℝ) ^ p) v :=
  signedCode_executes _ _ _ _ _

end PESS.QuantumAngleEncoding
