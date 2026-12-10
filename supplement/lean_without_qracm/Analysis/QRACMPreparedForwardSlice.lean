import Analysis.QRACMPreparedEigenstates

/-!
# Coherent forward Fourier precision on an entangled state

A single reversible transform word acts on the residue register. The
error bound sums squared errors over the spectator register, so it remains
the same when the residue is entangled with the half and recovery labels.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumQFT QuantumHadamard
open QuantumShiftCircuit QuantumStateMetric PaperWindowErasure PaperWindowRecovery

noncomputable section

local instance forwardSliceBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]

private def forwardDifference (m bits : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m bits) :=
  eraseFourierLabel m bits (labeledEigenstates m bits v) - cleanForward m bits v

private theorem labeled_smul (m bits : ℕ) (c : ℂ) (v : State (ZMod q)) :
    labeledEigenstates m bits (c • v) = c • labeledEigenstates m bits v := by
  simp only [labeledEigenstates, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem clean_smul (m bits : ℕ) (c : ℂ) (v : State (ZMod q)) :
    cleanForward m bits (c • v) = c • cleanForward m bits v := by
  funext z
  simp only [cleanForward, map_smul]
  by_cases hw : z.2 = 0 <;> by_cases ht : z.1.2 = 0 <;>
    simp [withWord, initialTime, hw, ht, Pi.smul_apply]

private theorem difference_smul (m bits : ℕ) (c : ℂ) (v : State (ZMod q)) :
    forwardDifference m bits (c • v) = c • forwardDifference m bits v := by
  unfold forwardDifference
  rw [labeled_smul, map_smul, clean_smul, smul_sub]

/-- The squared error scales with the slice's input mass. -/
theorem coherent_forward_precision_mass (n p : ℕ) (hq : q ≤ 2 ^ n) (v : State (ZMod q)) :
    mass (forwardDifference (coherentTimeBits n p) n v) ≤ (1/2 : ℝ)^(2*p) * mass v := by
  have hm : 0 ≤ mass v := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg (v r)
  by_cases hz : mass v = 0
  · have hv : v = 0 := by
      funext r
      have h := Finset.single_le_sum (fun z _ => Complex.normSq_nonneg (v z)) (Finset.mem_univ r)
      change Complex.normSq (v r) ≤ mass v at h
      rw [hz] at h
      exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))
    have he : forwardDifference (coherentTimeBits n p) n v = 0 := by
      rw [hv, show (0 : State (ZMod q)) = (0 : ℂ) • v by simp, difference_smul, zero_smul]
    rw [he, hz, mul_zero]
    simp [mass]
  · let c : ℂ := (Real.sqrt (mass v) : ℝ)
    let unit := c⁻¹ • v
    have hc : Complex.normSq c = mass v := by
      rw [Complex.normSq_ofReal, Real.mul_self_sqrt hm]
    have hcn : c ≠ 0 := by
      intro h
      apply hz
      simpa [h] using hc.symm
    have hu : mass unit = 1 := by
      rw [mass_smul, map_inv₀, hc, inv_mul_cancel₀ hz]
    have he : v = c • unit := by simp [unit, smul_smul, hcn]
    have hp := coherent_forward_precision n p n hq hq unit hu
    change ‖vector (forwardDifference (coherentTimeBits n p) n unit)‖ ≤ _ at hp
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [vector_norm_sq, ← pow_mul, Nat.mul_comm p 2] at hp2
    calc
      mass (forwardDifference (coherentTimeBits n p) n v) =
          mass v * mass (forwardDifference (coherentTimeBits n p) n unit) := by
            conv_lhs => rw [he, difference_smul, mass_smul, hc]
      _ ≤ _ := by rw [mul_comm]; gcongr

variable {W : Type} [Fintype W]

def forwardOnResidue (n p : ℕ) (u : State (Half q × W)) :
    State ((Bool × FourierWorkspace q (coherentTimeBits n p) n) × W) :=
  fun z => eraseFourierLabel (coherentTimeBits n p) n
    (publicLabeledState q (coherentTimeBits n p) n (fun x => u ((z.1.1,x),z.2))) z.1.2

def cleanForwardOnResidue (n p : ℕ) (u : State (Half q × W)) :
    State ((Bool × FourierWorkspace q (coherentTimeBits n p) n) × W) :=
  fun z => cleanForward (coherentTimeBits n p) n (fun x => u ((z.1.1,x),z.2)) z.1.2

private theorem mass_slices {Y : Type} [Fintype Y] (u : State ((Bool × Y) × W)) :
    mass u = ∑ j : Bool, ∑ w : W, mass (fun y => u ((j,y),w)) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun z : Bool × Y => ∑ w : W, Complex.normSq (u (z,w)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Coherent norm accuracy applies directly to the whole half and recovery workspace. -/
theorem forwardOnResidue_error (n p : ℕ) (hq : q ≤ 2 ^ n) (u : State (Half q × W)) :
    mass (forwardOnResidue n p u - cleanForwardOnResidue n p u) ≤
      (1/2 : ℝ)^(2*p) * mass u := by
  rw [mass_slices, mass_slices u]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro w _
  change mass (eraseFourierLabel (coherentTimeBits n p) n
      (publicLabeledState q (coherentTimeBits n p) n (fun x => u ((j,x),w))) -
      cleanForward (coherentTimeBits n p) n (fun x => u ((j,x),w))) ≤
    (1/2 : ℝ)^(2*p) * mass (fun x => u ((j,x),w))
  rw [publicLabeledState_eq q _ _ hq]
  exact coherent_forward_precision_mass n p hq (fun x => u ((j,x),w))

/-- The exact comparison state is the original prepared source's half-wise
forward transform with binary time and label scratch appended at zero. -/
theorem cleanForwardOnResidue_eq (n p : ℕ) (u : State (Half q × W))
    (j : Bool) (x : ZMod q) (y : ZMod (2 ^ coherentTimeBits n p)) (b : BitVec n) (w : W) :
    cleanForwardOnResidue n p u ((j,((x,y),b)),w) =
      if b = 0 ∧ y = 0 then liftLeft halfFourier u ((j,x),w) else 0 := by
  by_cases hb : b = 0 <;> by_cases hy : y = 0 <;>
    simp [cleanForwardOnResidue, cleanForward, withWord, initialTime, hb, hy, halfFourier,
      liftLeft_apply, liftRight_apply]

end
end PESS.QRACMPrepared
