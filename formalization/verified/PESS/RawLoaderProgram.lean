module

public import PESS.RawCoefficientProgram
public import PESS.RawAngleProgram
public import PESS.QuantumAngleWorkspace

@[expose] public section

/-!
# One integer program from frequency bits to loader-angle bits

The coefficient evaluator and angle evaluator are composed here, without
supplying either one's output as an external oracle.  Their integer outputs
are exactly the finite words used in the established quantum source.
-/

namespace PESS.RawLoaderProgram

open RawProgram RawNumeric RawNumericProgram QuantumAngleEncoding

set_option maxHeartbeats 2500000

def offsetProgram {n : ℕ} (p : ℕ) (value : Fin n) : Build n Fin :=
  ⟨n + 2, .step (.const (offset p))
    (.step (.add (lift value 1) (new (n := n) (extra := 1) 0 (by omega))) (.done _)),
    new (extra := 2) 1 (by omega)⟩

theorem offsetProgram_correct {n : ℕ} (p : ℕ) (value : Fin n) (v : Fin n → ℤ) :
    (offsetProgram p value).code.eval v (offsetProgram p value).result = v value + offset p := by
  have hv := value.isLt
  simp (disch := omega) [offsetProgram, Program.eval, Op.eval, extend, new, lift]

def alpha {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n Fin :=
  let source := RawCoefficientProgram.padded p B d a index
  let angle := RawAngleProgram.alphaRounded p source.result
  source.append (angle.append (offsetProgram p angle.result))

def beta {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) : Build n Fin :=
  let source := RawCoefficientProgram.padded p B d a index
  let angle := RawAngleProgram.betaRounded p source.result
  source.append (angle.append (offsetProgram p angle.result))

theorem encoded_integer (p : ℕ) (r : ℚ)
    (hr : |(RationalComplex.round p r : ℝ)| ≤ 8) :
    numerator p r + (offset p : ℤ) = ((encode p r).val : ℤ) := by
  have h := encode_exact p r hr
  have hz : ((encode p r).val : ℤ) - offset p = numerator p r := by exact_mod_cast h
  omega

theorem padded_rational_bound {m q R : ℕ} (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    NumericClipping.normSquare (NumericClipping.padded p B d a j) ≤ 4 / 9 := by
  unfold NumericClipping.padded NumericClipping.amplitude NumericClipping.clip
  split_ifs <;> simp_all [NumericClipping.normSquare, RationalComplex.zero] <;> norm_num

theorem alpha_correct {n m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val) :
    (alpha p B d a index).code.eval v (alpha p B d a index).result =
      ((alphaWord p (NumericClipping.padded p B d a j)).val : ℤ) := by
  let source := RawCoefficientProgram.padded p B d a index
  let angle := RawAngleProgram.alphaRounded p source.result
  let raw := RawNumericCoefficient.padded p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hs := RawCoefficientProgram.padded_correct p B d a index v j hj
  have ha := RawAngleProgram.alphaRounded_correct p source.result (source.code.eval v) raw hs
  have ho := offsetProgram_correct p angle.result (angle.code.eval (source.code.eval v))
  rw [ha, RawNumericAngles.alphaRounded_value, RawNumericCoefficient.padded_value] at ho
  have he := encoded_integer p (NumericAngles.alphaApprox p (NumericClipping.padded p B d a j))
    (dyadic_angle_bounds p _ (padded_rational_bound p B d a j)).1
  change _ = _ at he
  calc
    _ = numerator p (NumericAngles.alphaApprox p (NumericClipping.padded p B d a j)) + offset p := by
      simpa only [alpha, source, angle, Build.append, Program.eval_append, numerator] using ho
    _ = _ := he

theorem beta_correct {n m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val) :
    (beta p B d a index).code.eval v (beta p B d a index).result =
      ((betaWord p (NumericClipping.padded p B d a j)).val : ℤ) := by
  let source := RawCoefficientProgram.padded p B d a index
  let angle := RawAngleProgram.betaRounded p source.result
  let raw := RawNumericCoefficient.padded p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hs := RawCoefficientProgram.padded_correct p B d a index v j hj
  have ha := RawAngleProgram.betaRounded_correct p source.result (source.code.eval v) raw hs
  have ho := offsetProgram_correct p angle.result (angle.code.eval (source.code.eval v))
  rw [ha, RawNumericAngles.betaRounded_value, RawNumericCoefficient.padded_value] at ho
  have he := encoded_integer p (NumericAngles.betaApprox p (NumericClipping.padded p B d a j))
    (dyadic_angle_bounds p _ (padded_rational_bound p B d a j)).2
  calc
    _ = numerator p (NumericAngles.betaApprox p (NumericClipping.padded p B d a j)) + offset p := by
      simpa only [beta, source, angle, Build.append, Program.eval_append, numerator] using ho
    _ = _ := he

/-- The actual one-register source input is kept throughout computation. -/
def initial {R : ℕ} (j : Fin R) : Fin 1 → ℤ := fun _ => j.val

def computedAlpha {m q R : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : QuantumAngleCircuit.Word (width p) :=
  let code := alpha p B d a (0 : Fin 1)
  ⟨(code.code.eval (initial j) code.result).toNat % 2 ^ width p, Nat.mod_lt _ (by positivity)⟩

def computedBeta {m q R : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : QuantumAngleCircuit.Word (width p) :=
  let code := beta p B d a (0 : Fin 1)
  ⟨(code.code.eval (initial j) code.result).toNat % 2 ^ width p, Nat.mod_lt _ (by positivity)⟩

theorem computedAlpha_eq {m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    computedAlpha p B d a j = alphaWord p (NumericClipping.padded p B d a j) := by
  apply Fin.ext
  have h := alpha_correct p B d a (0 : Fin 1) (initial j) j rfl
  dsimp only [computedAlpha]
  rw [h, Int.toNat_natCast, Nat.mod_eq_of_lt (alphaWord p (NumericClipping.padded p B d a j)).isLt]

theorem computedBeta_eq {m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    computedBeta p B d a j = betaWord p (NumericClipping.padded p B d a j) := by
  apply Fin.ext
  have h := beta_correct p B d a (0 : Fin 1) (initial j) j rfl
  dsimp only [computedBeta]
  rw [h, Int.toNat_natCast, Nat.mod_eq_of_lt (betaWord p (NumericClipping.padded p B d a j)).isLt]

/-- All three angle computations use the full numerical integer program. -/
noncomputable def run {m q R : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : QuantumAmplification.State (Fin R × (QuantumAngleCircuit.Word (width p) × Bool))) :=
  QuantumAngleWorkspace.runAngle p false (computedAlpha p B d a)
    (QuantumAngleWorkspace.runAngle p true (computedBeta p B d a)
      (QuantumAngleWorkspace.runAngle p false (computedAlpha p B d a) v))

/-- Exact state-level refinement for every input state, including entangled flags.
The angle register is clean again at the end. -/
theorem run_zero {m q R : ℕ} [NeZero q] (p B : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (v : QuantumAmplification.State (Fin R × Bool)) :
    run p B d a (QuantumAngleWorkspace.zeroAngle v) =
      QuantumAngleWorkspace.zeroAngle
        (QuantumNumericLoader.unitary p (NumericClipping.padded p B d a) v) := by
  have ha : (computedAlpha (R := R) p B d a) =
      (fun j => alphaWord p (NumericClipping.padded p B d a j)) := funext (computedAlpha_eq p B d a)
  have hb : (computedBeta (R := R) p B d a) =
      (fun j => betaWord p (NumericClipping.padded p B d a j)) := funext (computedBeta_eq p B d a)
  unfold run
  rw [ha, hb]
  exact QuantumAngleWorkspace.runLoader_zero p (NumericClipping.padded p B d a)
    (padded_rational_bound p B d a) v

theorem alpha_steps {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) :
    (alpha p B d a index).code.steps = (RawCoefficientProgram.padded p B d a index).code.steps +
      2 * p ^ 2 + 32 * p + 29 := by
  simp only [alpha, Build.append, Program.steps_append, RawAngleProgram.alphaRounded_steps,
    offsetProgram, Program.steps]
  omega

theorem beta_steps {n m q : ℕ} (p B : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (index : Fin n) :
    (beta p B d a index).code.steps = (RawCoefficientProgram.padded p B d a index).code.steps +
      2 * p ^ 2 + 22 * p + 26 := by
  simp only [beta, Build.append, Program.steps_append, RawAngleProgram.betaRounded_steps,
    offsetProgram, Program.steps]
  omega

end PESS.RawLoaderProgram
