module

public import PESS.QuantumQFT
public import PESS.QuantumHadamard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Fourier measurement by phase estimation of a modular shift

Only a measured Fourier output is needed by the collision sampler. The
actual controlled modular-shift operation followed by a time-register QFT
has an exact mixture law in the q-Fourier basis. This avoids synthesizing
an in-place arbitrary-modulus QFT. Bounds on the finite phase-estimation
kernel, and the binary time-register circuit, are tracked separately.
-/

namespace PESS.QuantumFourierMeasurement

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumPreparation QuantumQFT

variable {q M : ℕ} [NeZero q] [NeZero M]

/-- A computational modular translation, with inverse translation by -a. -/
def shift (a : ZMod q) (v : State (ZMod q)) : State (ZMod q) := fun x => v (x + a)

omit [NeZero q] in
theorem shift_inverse (a : ZMod q) (v : State (ZMod q)) : shift (-a) (shift a v) = v := by
  funext x
  simp [shift]

theorem shift_mass (a : ZMod q) (v : State (ZMod q)) : mass (shift a v) = mass v := by
  unfold mass shift
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  rfl

theorem inverseQFT_shift (a : ZMod q) (v : State (ZMod q)) (r : ZMod q) :
    inverseQFT (shift a v) r = ZMod.stdAddChar (a * r) * inverseQFT v r := by
  have hsum :
      (∑ x : ZMod q, ZMod.stdAddChar (-(x * r)) * v (x + a)) =
      ZMod.stdAddChar (a * r) * ∑ x : ZMod q, ZMod.stdAddChar (-(x * r)) * v x := by
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar (-((x - a) * r)) * v x := by
        apply Fintype.sum_equiv (Equiv.addRight a)
        intro x
        simp
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have he : -((x - a) * r) = a * r + -(x * r) := by ring
        rw [he, AddChar.map_add_eq_mul]
        ring
  simp only [inverseQFT, ZMod.dft_apply, smul_eq_mul, shift, hsum]
  ring

/-- Uniform time register followed by the controlled modular translation. -/
noncomputable def timeState (v : State (ZMod q)) : State (ZMod q × ZMod M) :=
  fun xt => v (xt.1 + (xt.2.val : ZMod q)) / (Real.sqrt M : ℂ)

/-- Actual phase-estimation output before measuring the time register. -/
noncomputable def phaseOutput (v : State (ZMod q)) (y : ZMod M) : State (ZMod q) :=
  fun x => inverseQFT (fun t : ZMod M => timeState v (x, t)) y

/-- The output kernel for a single modular-shift eigenphase. -/
noncomputable def phaseKernel (r : ZMod q) (y : ZMod M) : ℂ :=
  inverseQFT (fun t : ZMod M =>
    ZMod.stdAddChar ((t.val : ZMod q) * r) / (Real.sqrt M : ℂ)) y

omit [NeZero q] in
theorem phaseOutput_sum (v : State (ZMod q)) (y : ZMod M) :
    phaseOutput v y = ∑ t : ZMod M,
      (ZMod.stdAddChar (-(t * y)) / (M : ℂ)) • shift (t.val : ZMod q) v := by
  funext x
  simp only [phaseOutput, timeState, inverseQFT, ZMod.dft_apply, smul_eq_mul]
  rw [Finset.sum_div]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift]
  apply Finset.sum_congr rfl
  intro t ht
  have hM : (Real.sqrt M : ℂ) ^ 2 = M := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M)
  calc
    _ = ZMod.stdAddChar (-(t * y)) * v (x + (t.val : ZMod q)) /
        (Real.sqrt M : ℂ) ^ 2 := by ring
    _ = _ := by rw [hM]; ring

theorem phaseKernel_sum (r : ZMod q) (y : ZMod M) :
    phaseKernel r y = ∑ t : ZMod M,
      (ZMod.stdAddChar (-(t * y)) / (M : ℂ)) *
        ZMod.stdAddChar ((t.val : ZMod q) * r) := by
  simp only [phaseKernel, inverseQFT, ZMod.dft_apply, smul_eq_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have hM : (Real.sqrt M : ℂ) ^ 2 = M := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M)
  calc
    _ = ZMod.stdAddChar (-(t * y)) * ZMod.stdAddChar ((t.val : ZMod q) * r) /
        (Real.sqrt M : ℂ) ^ 2 := by ring
    _ = _ := by rw [hM]; ring

theorem inverseQFT_sum {T : Type*} [Fintype T] (f : T → State (ZMod q)) :
    inverseQFT (∑ t, f t) = ∑ t, inverseQFT (f t) := by
  exact map_sum inverseFourierUnitary.toLinearEquiv f Finset.univ

/-- The modular-shift Fourier components are unchanged; only the time kernel appears. -/
theorem phaseOutput_diagonal (v : State (ZMod q)) (y : ZMod M) (r : ZMod q) :
    inverseQFT (phaseOutput v y) r = inverseQFT v r * phaseKernel r y := by
  rw [phaseOutput_sum, inverseQFT_sum, phaseKernel_sum, Finset.mul_sum]
  simp only [Finset.sum_apply, inverseQFT_smul, Pi.smul_apply, smul_eq_mul, inverseQFT_shift]
  apply Finset.sum_congr rfl
  intro t ht
  ring

/-- Exact mixture law: there are no interference cross terms in this measurement. -/
theorem phaseOutput_mixture (v : State (ZMod q)) (y : ZMod M) :
    mass (phaseOutput v y) = ∑ r : ZMod q,
      Complex.normSq (inverseQFT v r) * Complex.normSq (phaseKernel r y) := by
  rw [← inverseQFT_mass (phaseOutput v y)]
  simp only [mass, phaseOutput_diagonal, Complex.normSq_mul]

/-- Every eigenphase kernel is a probability distribution. -/
theorem phaseKernel_normalized (r : ZMod q) :
    (∑ y : ZMod M, Complex.normSq (phaseKernel r y)) = 1 := by
  change mass (inverseQFT (fun t : ZMod M =>
    ZMod.stdAddChar ((t.val : ZMod q) * r) / (Real.sqrt M : ℂ))) = 1
  rw [inverseQFT_mass]
  unfold mass
  simp only [Complex.normSq_div, sqrt_q_normSq, ZMod.stdAddChar_apply]
  have hc (t : ZMod M) : Complex.normSq (ZMod.toCircle ((t.val : ZMod q) * r) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

/-- Measurement is normalized for every input state, including entangled outcomes. -/
theorem phaseOutput_total (v : State (ZMod q)) :
    (∑ y : ZMod M, mass (phaseOutput v y)) = mass v := by
  simp only [phaseOutput_mixture]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, phaseKernel_normalized, mul_one]
  exact inverseQFT_mass v

end PESS.QuantumFourierMeasurement
