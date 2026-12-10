import Analysis.QRACMPreparedCoherentFourier
import Analysis.FiniteAbelianUniform

/-!
# Preparing the labeled Fourier eigenstates

The exact padded uniform initialization supplies the residue amplitudes.
A quadratic list of public two-bit phases multiplies the amplitude by the
required character. This uses the binary product of the two labels, with
no oracle for the arbitrary-modulus transform.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumQFT QuantumPaddedExecution QuantumExcessExecution
open QuantumFourierMeasurement QuantumShiftCircuit QuantumStateMetric PaperWindowErasure

noncomputable section

local instance uniformEigenBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable (q : ℕ) [NeZero q]

def phaseDigit (r x i j : ℕ) : ℂ :=
  if r.testBit i && x.testBit j then ZMod.stdAddChar ((2^i * 2^j : ℕ) : ZMod q) else 1

private theorem sum_char (s : Finset ℕ) (f : ℕ → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Every public phase has magnitude one. -/
theorem phaseDigit_norm (r x i j : ℕ) : ‖phaseDigit q r x i j‖ = 1 := by
  unfold phaseDigit
  split <;> simp [ZMod.stdAddChar_apply]

/-- The gate indexed by a pair of input and output bits contributes the
character of that product term when both bits are set. -/
theorem bit_phase_character (bits r x : ℕ) (hr : r < 2 ^ bits) (hx : x < 2 ^ bits) :
    (∏ i ∈ Finset.range bits, ∏ j ∈ Finset.range bits, phaseDigit q r x i j) =
      ZMod.stdAddChar ((r : ZMod q) * (x : ZMod q)) := by
  let digit (n i : ℕ) : ZMod q := if n.testBit i then (2^i : ℕ) else 0
  have hd (n : ℕ) (h : n < 2^bits) : (∑ i ∈ Finset.range bits, digit n i) = (n : ZMod q) := by
    have H := congrArg (fun z : ℕ => (z : ZMod q)) (QuantumShiftCircuit.sum_bits n bits h)
    simpa [digit, apply_ite] using H
  have hterm (i j : ℕ) : phaseDigit q r x i j = ZMod.stdAddChar (digit r i * digit x j) := by
    cases hr : r.testBit i <;> cases hx : x.testBit j <;> simp [phaseDigit,digit,hr,hx]
  simp_rw [hterm, ← sum_char]
  have hsum : (∑ i ∈ Finset.range bits, ∑ j ∈ Finset.range bits, digit r i * digit x j) =
      (r : ZMod q) * (x : ZMod q) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hd r hr, hd x hx]
  rw [hsum]

def publicPhasePairs (bits : ℕ) : List (Fin bits × Fin bits) :=
  List.ofFn (finProdFinEquiv.symm : Fin (bits*bits) → Fin bits × Fin bits)

theorem publicPhasePairs_count (bits : ℕ) : (publicPhasePairs bits).length = bits ^ 2 := by
  simp [publicPhasePairs, pow_two]

def publicPhaseProgram (bits r x : ℕ) : ℂ :=
  ((publicPhasePairs bits).map (fun ij => phaseDigit q r x ij.1 ij.2)).prod

theorem publicPhaseProgram_character (bits r x : ℕ) (hr : r < 2^bits) (hx : x < 2^bits) :
    publicPhaseProgram q bits r x = ZMod.stdAddChar ((r : ZMod q) * (x : ZMod q)) := by
  rw [publicPhaseProgram, publicPhasePairs, List.map_ofFn, List.prod_ofFn]
  trans ∏ ij : Fin bits × Fin bits, phaseDigit q r x ij.1 ij.2
  · exact Equiv.prod_comp (finProdFinEquiv.symm : Fin (bits*bits) ≃ Fin bits × Fin bits)
      (fun ij => phaseDigit q r x ij.1 ij.2)
  rw [Fintype.prod_prod_type]
  calc
    _ = ∏ i : Fin bits, ∏ j ∈ Finset.range bits, phaseDigit q r x i j := by
      apply Finset.prod_congr rfl
      intro i _
      exact Fin.prod_univ_eq_prod_range (fun j => phaseDigit q r x i j) bits
    _ = ∏ i ∈ Finset.range bits, ∏ j ∈ Finset.range bits, phaseDigit q r x i j :=
      Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.range bits, phaseDigit q r x i j) bits
    _ = _ := bit_phase_character q bits r x hr hx

theorem eigen_amplitude (r x : ZMod q) :
    eigen r x = ZMod.stdAddChar (r*x) / (Real.sqrt q : ℂ) := by
  have h : eigen r = forwardQFT (ket r) := by
    apply inverseFourierUnitary.toLinearEquiv.injective
    change inverseQFT (eigen r) = inverseQFT (forwardQFT (ket r))
    rw [inverse_forward,eigen,show inverseQFT (inverseFourierUnitary.inverse (ket r)) = ket r from
      inverseFourierUnitary.apply_inverse _]
  rw [h]
  simp only [forwardQFT, Pi.smul_apply, smul_eq_mul, ExcessFourier.fourierPlus_apply, ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Valid padded indices of the actual uniform initialization followed by
the public bit-phase word give the corresponding Fourier eigenstate.
The initialization's extra flag is deterministically true there. -/
theorem prepared_eigen_from_native_uniform (bits : ℕ) (hbits : q ≤ 2 ^ bits) (r x : ZMod q) :
    publicPhaseProgram q bits r.val x.val *
      FiniteAbelianUniform.initialization q (ket (FiniteAbelianUniform.init q))
        (prefixIndex (sourceDimension_bounds q).1 x,true) = eigen r x := by
  rw [FiniteAbelianUniform.initialization_zero, FiniteAbelianUniform.state_at]
  have hx : (prefixIndex (sourceDimension_bounds q).1 x).val < q := x.val_lt
  simp only [Bool.true_and, hx, decide_true, ite_true]
  rw [publicPhaseProgram_character q bits _ _ (r.val_lt.trans_le hbits) (x.val_lt.trans_le hbits),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, eigen_amplitude]
  ring

def publicLabeledState (m bits : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m bits) :=
  ∑ r : ZMod q, v r • withWord (initialTime m (fun x =>
    publicPhaseProgram q bits r.val x.val *
      FiniteAbelianUniform.initialization q (ket (FiniteAbelianUniform.init q))
        (prefixIndex (sourceDimension_bounds q).1 x,true))) (residueName bits r)

theorem publicLabeledState_eq (m bits : ℕ) (hq : q ≤ 2 ^ bits) (v : State (ZMod q)) :
    publicLabeledState q m bits v = labeledEigenstates m bits v := by
  unfold publicLabeledState labeledEigenstates
  apply Finset.sum_congr rfl
  intro r _
  have hr := funext (prepared_eigen_from_native_uniform q bits hq r)
  rw [hr]

/-- Uniform initialization, the public bit phases and native phase-label
erasure approximate the forward transform with clean scratch. -/
theorem public_forward_precision (n p : ℕ) (hq : q ≤ 2 ^ n) (v : State (ZMod q))
    (hv : mass v = 1) :
    ‖vector (eraseFourierLabel (coherentTimeBits n p) n
      (publicLabeledState q (coherentTimeBits n p) n v) -
        cleanForward (coherentTimeBits n p) n v)‖ ≤ (1/2 : ℝ)^p := by
  rw [publicLabeledState_eq q _ _ hq]
  exact coherent_forward_precision n p n hq hq v hv

end
end PESS.QRACMPrepared
