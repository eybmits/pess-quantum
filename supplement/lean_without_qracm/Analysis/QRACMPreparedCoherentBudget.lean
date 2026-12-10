import Analysis.QRACMPreparedCoherentTotal
import Analysis.QRACMPreparedBudget
import Analysis.QRACMPreparedPhaseDecoder
import Analysis.QRACMPreparedPublicPhase

/-!
# Concrete stage costs at the coherent sampler's precision

The ledger charges the native phase-estimation words when the source or its
inverse is used. It also charges the physical rounding/XOR circuit and
the native expansions of the public two-bit phases. The compressed table
marker, uniform source and coefficient rotation are accounted separately.
-/

namespace PESS.QRACMPrepared

open QuantumAmplification QuantumPreparation SearchExecution WindowCappedTables
open WordArithmeticProgram QuantumAlg

noncomputable section

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem coherentFits (n p : ℕ) (hq : q ≤ 2 ^ n) : q ≤ 2 ^ coherentTimeBits n p :=
  hq.trans (Nat.pow_le_pow_right (by decide) (by unfold coherentTimeBits; omega))

/-- Actual events of the forward phase and basis-label word, including its
inverse phase computation. Uniform initialization is a separate stage. -/
def forwardPhaseEvents (n p : ℕ) (hq : q ≤ 2 ^ n) : ℕ :=
  let m := coherentTimeBits n p
  2 * NumericSamplerResources.phaseGateCount q m (coherentFits n p hq) +
    (phaseDecoderCircuit q m n).eventCost.card +
    ((nativePublicPhaseWord q n).map (fun c => c.eventTrace.length)).sum

def forwardPhaseEventBound (n p : ℕ) : ℕ :=
  let m := coherentTimeBits n p
  let w := phaseDecoderWidth m n
  12018 * (m+1)^3 + (12 * (w+1+344*(w+1)^2) + 2*n) + 5*n^2

theorem forwardPhaseEvents_bound (n p : ℕ) (hq : q ≤ 2 ^ n) :
    forwardPhaseEvents n p hq ≤ forwardPhaseEventBound n p := by
  let m := coherentTimeBits n p
  have hphase := (coherent_phase_cost n p hq).2
  have hdecode := WordArithmeticNative.native_event_bound (phaseDecoderProgram q m n)
    (phaseDecoderOutputs m n)
  have hs : (phaseDecoderProgram q m n).steps = 8 := rfl
  rw [hs] at hdecode
  have hdecode' : (phaseDecoderCircuit q m n).eventCost.card ≤
      12 * (phaseDecoderWidth m n + 1 + 344 * (phaseDecoderWidth m n + 1)^2) + 2*n :=
    hdecode.trans_eq (by ring)
  unfold forwardPhaseEvents forwardPhaseEventBound
  rw [nativePublicPhaseWord_events]
  exact Nat.add_le_add_right (Nat.add_le_add hphase hdecode') _

omit [NeZero q] in
/-- Sum of the physical widths of the public, phase-estimation and integer
decoder interfaces gives a conservative workspace bound. -/
theorem forwardPhase_physical_bits (n p : ℕ) :
    let m := coherentTimeBits n p
    let w := phaseDecoderWidth m n
    (n+n) + QuantumNativeShift.interfaceWidth m + phaseDecoderPhysicalBits q m n ≤
      3*n + 2*m + 4*w + 3 + 1032*(w+1)^2 := by
  intro m w
  rw [QuantumNativeShift.qubit_count]
  have h := phaseDecoderPhysicalBits_bound q m n
  change phaseDecoderPhysicalBits q m n ≤ 4*w+3+1032*(w+1)^2+n at h
  omega

theorem coherent_width_selected_precision (n : ℕ) :
    coherentTimeBits n (3*(n+2)) = 10*n+13 ∧
      phaseDecoderWidth (coherentTimeBits n (3*(n+2))) n = 11*n+15 := by
  unfold coherentTimeBits phaseDecoderWidth
  omega

/-- The selected coherent source has the same search exponent when its
increased recovery precision is charged at the actual tape length. -/
theorem coherent_balanced_stage_budget (left right : List ℕ)
    (hl : ∀ a ∈ left, a < q) (hr : ∀ a ∈ right, a < q)
    (hUV : left.length ≤ right.length) (hbal : right.length ≤ left.length+1) (j : ℕ)
    (hj : j < preparedCap (2 ^ right.length)) :
    let ell := left.length + right.length
    let A := Fin (ell + 1) × Addresses left right (left.length / 10) (right.length / 10) q
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) *
      ((2 * (20 * (ell+3)) * searchCap A : ℕ) : ℝ) ≤
      24576 * (20 * ((ell : ℝ) + 1)) * Real.sqrt (tableOverhead left right) *
        (2 : ℝ) ^ ((11 : ℝ) * ((ell : ℝ) + 1) / 40) := by
  intro ell A
  let calls := (amplificationCode j).count Instruction.prepare + (amplificationCode j).count Instruction.inversePrepare
  have h := balanced_stage_budget left right q (NeZero.pos q) hl hr hUV hbal j hj
  have hlen : 2 * (20*(ell+3)) * searchCap A ≤ 3 * (2 * (20*(ell+1)) * searchCap A) := by
    rw [← Nat.mul_assoc 3]
    apply Nat.mul_le_mul_right
    omega
  have hcast : ((2 * (20*(ell+3)) * searchCap A : ℕ) : ℝ) ≤
      3 * ((2 * (20*(ell+1)) * searchCap A : ℕ) : ℝ) := by exact_mod_cast hlen
  calc
    _ ≤ (calls : ℝ) * (3 * ((2*(20*(ell+1))*searchCap A : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = 3 * ((calls : ℝ) * ((2*(20*(ell+1))*searchCap A : ℕ) : ℝ)) := by ring
    _ ≤ 3 * (8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt (tableOverhead left right) *
        (2 : ℝ) ^ ((11 : ℝ) * ((ell : ℝ) + 1) / 40)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Over all rounds, the emitted forward components are charged every time
source preparation or reversal is called. The final inverse readout is
charged separately once by `native_readout_cost`. -/
theorem forwardPhaseEvents_amplification (n K j : ℕ) (hq : q ≤ 2 ^ n)
    (hK : 0 < K) (hj : j < preparedCap K) :
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) *
      forwardPhaseEvents n (3*(n+2)) hq ≤
      (128 * Real.sqrt K) * forwardPhaseEventBound n (3*(n+2)) := by
  have hc := counted_amplification_calls K j hK hj
  have hd : (forwardPhaseEvents n (3*(n+2)) hq : ℝ) ≤ forwardPhaseEventBound n (3*(n+2)) := by
    exact_mod_cast forwardPhaseEvents_bound n (3*(n+2)) hq
  exact mul_le_mul hc hd (by positivity) (by positivity)

end
end PESS.QRACMPrepared
