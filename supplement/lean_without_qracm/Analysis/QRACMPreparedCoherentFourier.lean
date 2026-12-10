import Analysis.QRACMPreparedNativeReadout
import PESS.NumericSamplerResources

set_option maxRecDepth 4000

/-!
# Coherent phase-label erasure for the forward arbitrary-modulus transform

A Fourier eigenstate is prepared with its input label still present.
The native binary phase-estimation circuit computes that label again, then
a reversible XOR erases it and the phase circuit is reversed. The error
bound applies before any measurement of the time register.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumQFT QuantumExcessExecution
open QuantumFourierMeasurement QuantumPhaseBounds QuantumShiftCircuit QuantumHadamard
open QuantumStateMetric PaperWindowErasure PaperWindowRecovery

noncomputable section

local instance coherentFourierBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

def eigen (r : ZMod q) : State (ZMod q) := inverseFourierUnitary.inverse (ket r)

theorem eigen_mass (r : ZMod q) : mass (eigen r) = 1 := by
  rw [eigen, Unitary.mass_preserved, ket_mass]

private theorem inverse_eigen (r : ZMod q) : inverseQFT (eigen r) = ket r :=
  inverseFourierUnitary.apply_inverse _

private theorem phaseOutput_eigen (r : ZMod q) (m : ℕ) (y : ZMod (2 ^ m)) :
    phaseOutput (eigen r) y = phaseKernel r y • eigen r := by
  apply inverseFourierUnitary.toLinearEquiv.injective
  change inverseQFT (phaseOutput (eigen r) y) = inverseQFT (phaseKernel r y • eigen r)
  rw [inverseQFT_smul, inverse_eigen]
  funext k
  rw [phaseOutput_diagonal, inverse_eigen]
  by_cases hk : k = r
  · subst k
    simp [ket]
  · simp [ket,hk]

def phaseUnitary (m : ℕ) : Unitary (ZMod q × ZMod (2 ^ m)) :=
  combined (QuantumNativeMeasurement.executionCircuit m)

private theorem phaseUnitary_eigen (r : ZMod q) (m : ℕ)
    (x : ZMod q) (y : ZMod (2 ^ m)) :
    phaseUnitary m (initialTime m (eigen r)) (x,y) = phaseKernel r y * eigen r x := by
  rw [phaseUnitary, combined_executes, QuantumNativeMeasurement.executionCircuit_refines,
    phaseCircuit_executes, phaseOutput_eigen]
  rfl

def residueName (bits : ℕ) (r : ZMod q) : BitVec bits :=
  BitVec.ofNat bits r.val

theorem residueName_injective (bits : ℕ) (hq : q ≤ 2 ^ bits) :
    Function.Injective (residueName (q:=q) bits) := by
  intro r s h
  have he := congrArg BitVec.toNat h
  simp only [residueName, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (r.val_lt.trans_le hq),
    Nat.mod_eq_of_lt (s.val_lt.trans_le hq)] at he
  exact ZMod.val_injective q he

def eraseName (m bits : ℕ) : ZMod q × ZMod (2 ^ m) → BitVec bits :=
  fun zy => residueName bits (decode (q:=q) zy.2)

private theorem wrong_eigen (r : ZMod q) (m bits : ℕ) (hq : q ≤ 2 ^ bits) :
    wrong (eraseName (q:=q) m bits) (residueName bits r)
      (phaseUnitary m (initialTime m (eigen r))) ≤ (q : ℝ) ^ 2 / (2 : ℝ) ^ m := by
  unfold wrong
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hterm (y : ZMod (2 ^ m)) :
      (∑ x : ZMod q, if eraseName m bits (x,y) = residueName bits r then 0 else
        Complex.normSq (phaseUnitary m (initialTime m (eigen r)) (x,y))) =
      if decode y ≠ r then Complex.normSq (phaseKernel r y) else 0 := by
    by_cases h : decode y = r
    · simp [eraseName,h]
    · have hne : residueName bits (decode y) ≠ residueName bits r :=
        fun he => h (residueName_injective bits hq he)
      simp only [eraseName, ite_eq_right hne, ite_eq_left h,
        phaseUnitary_eigen, Complex.normSq_mul, ← Finset.mul_sum,
        show (∑ x, Complex.normSq (eigen r x)) = 1 from eigen_mass r, mul_one]
  simp_rw [hterm]
  have H := wrong_kernel_mass (M := 2 ^ m) r
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using H

/-- Execute native coherent phase estimation, XOR the decoded label, and
reverse the full circuit. The error includes the original label and the
returned time-register scratch. -/
theorem coherent_eigen_erasure (r : ZMod q) (m bits : ℕ) (hq : q ≤ 2 ^ bits) :
    mass (erase (phaseUnitary m) (eraseName m bits) (initialTime m (eigen r)) (residueName bits r) -
      withWord (initialTime m (eigen r)) 0) ≤ 2 * (q : ℝ) ^ 2 / (2 : ℝ) ^ m := by
  rw [erase_error]
  have H := mul_le_mul_of_nonneg_left (wrong_eigen r m bits hq) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mul_div_assoc] using H

abbrev FourierWorkspace (q m bits : ℕ) := (ZMod q × ZMod (2 ^ m)) × BitVec bits

def labeledEigenstates (m bits : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m bits) :=
  ∑ r : ZMod q, v r • withWord (initialTime m (eigen r)) (residueName bits r)

def cleanForward (m bits : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m bits) :=
  withWord (initialTime m (inverseFourierUnitary.inverse v)) 0

def eraseFourierLabel (m bits : ℕ) : Unitary (FourierWorkspace q m bits) :=
  let U := phaseUnitary (q:=q) m
  ((liftLeft U).comp (permutation (copyWord (eraseName (q:=q) m bits)))).comp (liftLeft U.inverse)

private theorem eraseFourierLabel_basis (r : ZMod q) (m bits : ℕ) :
    eraseFourierLabel m bits (withWord (initialTime m (eigen r)) (residueName bits r)) =
      erase (phaseUnitary m) (eraseName m bits) (initialTime m (eigen r)) (residueName bits r) :=
  rfl

private theorem cleanForward_sum (m bits : ℕ) (v : State (ZMod q)) :
    cleanForward m bits v =
      ∑ r : ZMod q, v r • withWord (initialTime m (eigen r)) 0 := by
  have hv : (∑ r : ZMod q, v r • ket r) = v := by
    classical
    funext z
    simp [Finset.sum_apply, ket, Pi.smul_apply, smul_eq_mul, mul_ite]
  have he : inverseFourierUnitary.inverse v = ∑ r : ZMod q, v r • eigen r := by
    calc
      _ = inverseFourierUnitary.inverse (∑ r : ZMod q, v r • ket r) :=
        congrArg inverseFourierUnitary.inverse hv.symm
      _ = _ := by simp only [eigen, map_sum, map_smul]
  funext z
  unfold cleanForward
  rw [he]
  by_cases h : z.2 = 0 ∧ z.1.2 = 0
  · simp [withWord, initialTime, h.1, h.2, Finset.sum_apply, Pi.smul_apply]
  · have hh : z.2 ≠ 0 ∨ z.1.2 ≠ 0 := not_and_or.mp h
    rcases hh with hh | hh <;> simp [withWord,initialTime,hh,Finset.sum_apply,Pi.smul_apply]

/-- The coherent erasure circuit completes a forward transform on arbitrary
normalized amplitudes once the corresponding labeled eigenstates have
been prepared. Its error includes all time, label and data amplitudes.
-/
theorem coherent_forward_error (m bits : ℕ) (hq : q ≤ 2 ^ bits) (v : State (ZMod q))
    (hv : mass v = 1) :
    ‖vector (eraseFourierLabel m bits (labeledEigenstates m bits v) - cleanForward m bits v)‖ ≤
      (q : ℝ) * Real.sqrt (2 * (q : ℝ)^2 / (2 : ℝ)^m) := by
  let err := fun r : ZMod q =>
    erase (phaseUnitary m) (eraseName m bits) (initialTime m (eigen r)) (residueName bits r) -
      withWord (initialTime m (eigen r)) 0
  have he : eraseFourierLabel m bits (labeledEigenstates m bits v) - cleanForward m bits v =
      ∑ r : ZMod q, v r • err r := by
    rw [cleanForward_sum, labeledEigenstates]
    rw [map_sum]
    simp only [map_smul]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← smul_sub]
    exact congrArg (v r • ·) (congrArg (· - withWord (initialTime m (eigen r)) 0)
      (eraseFourierLabel_basis r m bits))
  rw [he]
  have hvec : vector (∑ r : ZMod q, v r • err r) =
      ∑ r : ZMod q, v r • vector (err r) := by
    ext z
    simp [vector, Finset.sum_apply, Pi.smul_apply]
  rw [hvec]
  apply (norm_sum_le _ _).trans
  have hpoint (r : ZMod q) :
      ‖v r • vector (err r)‖ ≤ Real.sqrt (2 * (q : ℝ)^2 / (2 : ℝ)^m) := by
    rw [norm_smul]
    have hv₀ : ‖v r‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [← Complex.normSq_eq_norm_sq, one_pow, ← hv]
      exact Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (v x)) (Finset.mem_univ _)
    have herr : ‖vector (err r)‖ ≤ Real.sqrt (2 * (q : ℝ)^2 / (2 : ℝ)^m) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [vector_norm_sq, Real.sq_sqrt (by positivity)]
      exact coherent_eigen_erasure r m bits hq
    exact (mul_le_mul hv₀ herr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (Finset.sum_le_sum (fun r _ => hpoint r)).trans_eq (by simp)

/-- Number of phase-estimation wires sufficient for precision `2^-p` on
every normalized input, given `q ≤ 2^n`. -/
def coherentTimeBits (n p : ℕ) : ℕ := 4*n + 2*p + 1

theorem coherent_forward_precision (n p bits : ℕ) (hn : q ≤ 2 ^ n) (hq : q ≤ 2 ^ bits)
    (v : State (ZMod q)) (hv : mass v = 1) :
    ‖vector (eraseFourierLabel (coherentTimeBits n p) bits
      (labeledEigenstates (coherentTimeBits n p) bits v) -
        cleanForward (coherentTimeBits n p) bits v)‖ ≤ (1/2 : ℝ)^p := by
  apply (coherent_forward_error _ bits hq v hv).trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), coherentTimeBits]
  have hn' : (q : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast hn
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ q by positivity) hn' 4
  calc
    _ = 2 * (q : ℝ)^4 / (2 : ℝ)^(4*n+2*p+1) := by ring
    _ ≤ 2 * ((2 : ℝ)^n)^4 / (2 : ℝ)^(4*n+2*p+1) := by gcongr
    _ = ((1/2 : ℝ)^p)^2 := by
      rw [← pow_mul, Nat.mul_comm n 4, pow_add, pow_add,
        show (2 : ℝ) ^ 1 = 2 by norm_num, ← pow_mul, Nat.mul_comm p 2,
        show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      have h₁ : (2 : ℝ) ^ (4*n) ≠ 0 := by positivity
      have h₂ : (2 : ℝ) ^ (2*p) ≠ 0 := by positivity
      field_simp

/-- The two phase words in coherent erasure are the native forward and
reverse executions. The clean integer decoding and XOR are separate from
this phase-gate ledger. -/
theorem coherent_phase_cost (n p : ℕ) (hq : q ≤ 2 ^ n) :
    let m := coherentTimeBits n p
    let fits : q ≤ 2 ^ m := hq.trans (Nat.pow_le_pow_right (by decide)
      (by change n ≤ 4*n + 2*p + 1; omega))
    QuantumNativeMeasurement.executionCircuit (q := q) m =
        QuantumNativeShift.nativePhaseCircuit q m fits ∧
      2 * NumericSamplerResources.phaseGateCount q m fits ≤ 12018 * (m+1)^3 := by
  intro m fits
  refine ⟨QuantumNativeMeasurement.executionCircuit_native m fits, ?_⟩
  calc
    _ ≤ 2 * (6009 * (m+1)^3) :=
      Nat.mul_le_mul_left 2 (NumericSamplerResources.phaseGateCount_bound q m fits)
    _ = _ := by rw [← Nat.mul_assoc]

end
end PESS.QRACMPrepared
