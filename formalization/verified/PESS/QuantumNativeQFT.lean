module

public import PESS.QuantumQFT
public import QuantumAlg.Primitives.QFT.Native.Inverse.FourierMatrix
public import QuantumAlg.Primitives.QFT.Native.Inverse.Resources
import all QuantumAlg.Primitives.QFT.Mathematics
import all QuantumAlg.Primitives.QFT.Native.Inverse
import all QuantumAlg.Core.Base.Accounting.ResourcePool

@[expose] public section

/-!
# The actual standard-gate binary inverse Fourier circuit

This bridge reuses the pinned, Apache-licensed Lean-QuantumAlg construction
and its proved exact native gate ledger. The generated circuit has no
oracle calls. Its actual matrix is identified with the normalized ZMod DFT
used in the PESS phase-estimation measurement proof.
-/

namespace PESS.QuantumNativeQFT

open scoped BigOperators
open QuantumAlg QuantumFourierTransform.Native

instance power_two_neZero (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩

noncomputable def nativeMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (onBinaryLabels (inverseCircuit .empty n) OracleModel.emptyInterpretation :
    HilbertOperator (Qubits n))

theorem omega_character (n k : ℕ) :
    ω n ^ k = ZMod.stdAddChar (k : ZMod (2 ^ n)) := by
  have h1 : ω n = ZMod.stdAddChar (1 : ZMod (2 ^ n)) := by
    rw [show (1 : ZMod (2 ^ n)) = ((1 : ℤ) : ZMod (2 ^ n)) by simp,
      ZMod.stdAddChar_coe]
    unfold ω
    congr 1
    push_cast
    ring
  rw [h1, ← AddChar.map_nsmul_eq_pow]
  simp

theorem nativeMatrix_entry (n : ℕ) (r j : Fin (2 ^ n)) :
    nativeMatrix n r j = (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ *
      ZMod.stdAddChar (-((j.val : ZMod (2 ^ n)) * (r.val : ZMod (2 ^ n)))) := by
  unfold nativeMatrix
  rw [qftNative_inverseCircuit_binaryMatrix]
  change star (QFTOperator n j r) = _
  rw [QFTOperator_entry, star_mul, star_invSqrtN, omega_character]
  change ((starRingEnd ℂ) (ZMod.stdAddChar ((j.val * r.val : ℕ) : ZMod (2 ^ n)))) * invSqrtN n = _
  rw [ExcessFourier.conjugate_character]
  simp [invSqrtN, mul_comm]

theorem finEquiv_eq_natCast (q : ℕ) [NeZero q] (j : Fin q) :
    ZMod.finEquiv q j = (j.val : ZMod q) := by
  have hv : (ZMod.finEquiv q j).val = j.val := by
    cases q with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ q => rfl
  rw [← hv, ZMod.natCast_zmod_val]

/-- Actual matrix action, with the literal integer register labels. -/
noncomputable def nativeApply (n : ℕ) (v : ZMod (2 ^ n) → ℂ) : ZMod (2 ^ n) → ℂ :=
  fun r => ∑ j : Fin (2 ^ n), nativeMatrix n ⟨r.val, r.val_lt⟩ j * v (j.val : ZMod (2 ^ n))

theorem nativeApply_eq_inverseQFT (n : ℕ) (v : ZMod (2 ^ n) → ℂ) :
    nativeApply n v = QuantumExcessExecution.inverseQFT v := by
  funext r
  unfold nativeApply QuantumExcessExecution.inverseQFT
  rw [ZMod.dft_apply]
  simp_rw [nativeMatrix_entry, ZMod.natCast_zmod_val]
  have hs : (∑ j : Fin (2 ^ n),
      ZMod.stdAddChar (-((j.val : ZMod (2 ^ n)) * r)) * v (j.val : ZMod (2 ^ n))) =
      ∑ j : ZMod (2 ^ n), ZMod.stdAddChar (-(j * r)) * v j := by
    simpa only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, finEquiv_eq_natCast] using (ZMod.finEquiv (2 ^ n)).toEquiv.sum_comp
      (fun j : ZMod (2 ^ n) => ZMod.stdAddChar (-(j * r)) * v j)
  calc
    _ = (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ j : Fin (2 ^ n),
          ZMod.stdAddChar (-((j.val : ZMod (2 ^ n)) * r)) * v (j.val : ZMod (2 ^ n)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [hs]; simp only [smul_eq_mul]; ring

/-- These are counts of the generated native word, with no queried Fourier oracle. -/
theorem single_qubit_gate_count (n : ℕ) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate AlgorithmGate.Coordinate.singleQubit)
      (inverseCircuit .empty n).eventCost = n + 3 * n.choose 2 := by
  rw [qftNative_inverseCircuit_event_count]
  simp

theorem cnot_gate_count (n : ℕ) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate AlgorithmGate.Coordinate.cnot)
      (inverseCircuit .empty n).eventCost = 2 * n.choose 2 + 3 * (n / 2) := by
  rw [qftNative_inverseCircuit_event_count]
  simp

theorem total_gate_count_bound (n : ℕ) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate AlgorithmGate.Coordinate.singleQubit)
        (inverseCircuit .empty n).eventCost +
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate AlgorithmGate.Coordinate.cnot)
        (inverseCircuit .empty n).eventCost ≤ 5 * n ^ 2 + 3 * n := by
  rw [single_qubit_gate_count, cnot_gate_count]
  have hchoose : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv := Nat.div_le_self (n * (n - 1)) 2
    have hsub : n - 1 ≤ n := Nat.sub_le _ _
    nlinarith
  have hhalf : n / 2 ≤ n / 2 := le_rfl
  omega

end PESS.QuantumNativeQFT
