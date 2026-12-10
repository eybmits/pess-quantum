import Analysis.QRACMPreparedCoherentBudget
import Analysis.FiniteAbelianUniformExecution

/-!
# Native uniform initialization and public phases of the forward transform

The actual uniform construction and actual addressed phases agree with the
labeled eigenstate preparation used in the coherent sampler. Their emitted
resources are charged together with native phase estimation and rounding.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAlg QuantumAmplification QuantumPreparation QuantumPaddedExecution
open QuantumShiftCircuit QuantumStateMetric PaperWindowErasure

noncomputable section

local instance uniformExecutionBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable (q : ℕ) [NeZero q]

/-- Read the diagonal matrix entries of the literal emitted phase word. -/
def nativePublicAmplitude (n r x : ℕ) : ℂ :=
  ((publicPhasePairs n).map (fun ij =>
    ((phasePairCircuit q ij.1 ij.2).matrix OracleModel.emptyInterpretation)
      (phasePairBasis n r x) (phasePairBasis n r x))).prod

theorem nativePublicAmplitude_eq (n r x : ℕ) :
    nativePublicAmplitude q n r x = publicPhaseProgram q n r x := by
  unfold nativePublicAmplitude publicPhaseProgram
  congr 1
  apply List.map_congr_left
  intro ij _
  rw [phasePairCircuit_entry, ite_eq_left rfl]

def nativeUniformLabeledState (m n : ℕ) (v : State (ZMod q)) : State (FourierWorkspace q m n) :=
  ∑ r : ZMod q, v r • withWord (initialTime m (fun x =>
    nativePublicAmplitude q n r.val x.val *
      FiniteAbelianUniformExecution.run q false (ket (FiniteAbelianUniform.init q))
        (prefixIndex (sourceDimension_bounds q).1 x,true))) (residueName n r)

theorem nativeUniformLabeledState_eq (m n : ℕ) (v : State (ZMod q)) :
    nativeUniformLabeledState q m n v = publicLabeledState q m n v := by
  simp only [nativeUniformLabeledState, publicLabeledState, nativePublicAmplitude_eq,
    FiniteAbelianUniformExecution.run_apply]

/-- The probability proof's spectral front end can be replayed with the
native uniform word and the native public phases. -/
theorem native_uniform_forward_precision (n p : ℕ) (hq : q ≤ 2 ^ n) (v : State (ZMod q))
    (hv : mass v = 1) :
    ‖vector (eraseFourierLabel (coherentTimeBits n p) n
      (nativeUniformLabeledState q (coherentTimeBits n p) n v) -
        cleanForward (coherentTimeBits n p) n v)‖ ≤ (1/2 : ℝ)^p := by
  rw [nativeUniformLabeledState_eq]
  exact public_forward_precision q n p hq v hv

private theorem uniform_gate_strict (n : ℕ) (hq : q ≤ 2 ^ n) (inverse : Bool) :
    FiniteAbelianUniformExecution.cost q inverse ≤ FiniteAbelianUniformExecution.gateBound n := by
  apply (FiniteAbelianUniformExecution.costs q inverse).1.trans
  unfold FiniteAbelianUniformExecution.gateBound
  have h := NumericSamplerResources.indexBits_le q n (NeZero.pos q) hq
  gcongr

/-- The native uniform subroutine is included for a forward source call or
its inverse. The measured inverse transform has its own one-shot ledger. -/
theorem forwardWithUniformEvents_amplification (n K j : ℕ) (hq : q ≤ 2 ^ n)
    (hK : 0 < K) (hj : j < preparedCap K) (inverse : Bool) :
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) *
      (forwardPhaseEvents n (3*(n+2)) hq + FiniteAbelianUniformExecution.cost q inverse) ≤
      (128 * Real.sqrt K) * (forwardPhaseEventBound n (3*(n+2)) +
        FiniteAbelianUniformExecution.gateBound n) := by
  have hc := counted_amplification_calls K j hK hj
  have hd : (forwardPhaseEvents n (3*(n+2)) hq : ℝ) + FiniteAbelianUniformExecution.cost q inverse ≤
      forwardPhaseEventBound n (3*(n+2)) + FiniteAbelianUniformExecution.gateBound n := by
    exact_mod_cast Nat.add_le_add (forwardPhaseEvents_bound _ _ hq) (uniform_gate_strict q n hq inverse)
  exact mul_le_mul hc hd (by positivity) (by positivity)

/-- Physical width of the same phases, decoder and uniform setup. -/
theorem forwardWithUniform_physical_bits (n p : ℕ) (hq : q ≤ 2 ^ n) :
    let m := coherentTimeBits n p
    let w := phaseDecoderWidth m n
    (n+n) + QuantumNativeShift.interfaceWidth m + phaseDecoderPhysicalBits q m n +
      FiniteAbelianUniformExecution.bits q ≤
      3*n+2*m+4*w+3+1032*(w+1)^2 + FiniteAbelianUniformExecution.bitBound n := by
  intro m w
  refine Nat.add_le_add (forwardPhase_physical_bits (q:=q) n p) ?_
  apply (FiniteAbelianUniformExecution.costs q false).2.trans
  unfold FiniteAbelianUniformExecution.bitBound
  have h := NumericSamplerResources.indexBits_le q n (NeZero.pos q) hq
  gcongr

end
end PESS.QRACMPrepared
