import Analysis.QRACMPreparedEigenstates
import QuantumAlg.Primitives.QFT.Primitive

/-!
# Physical public bit phases

Every residue/label pair uses the existing native five-gate controlled
phase. The primitive tests the two actual wire coordinates and produces
exactly the character used in the prepared eigenstates.
-/

namespace PESS.QRACMPrepared

open QuantumAlg

noncomputable section

variable (q : ℕ) [NeZero q]

private def leftPhaseWire {n : ℕ} (i : Fin n) : Fin (n+n) := ⟨i.val, by have := i.isLt; omega⟩

private def rightPhaseWire {n : ℕ} (j : Fin n) : Fin (n+n) := ⟨n+j.val, by have := j.isLt; omega⟩

private theorem phaseWire_ne {n : ℕ} (i j : Fin n) : leftPhaseWire i ≠ rightPhaseWire j := by
  intro h
  have hh := congrArg Fin.val h
  have hi := i.isLt
  simp only [leftPhaseWire, rightPhaseWire] at hh
  omega

def phasePairAngle (i j : ℕ) : ℝ := 2 * Real.pi * ((2^i * 2^j : ℕ) : ℝ) / q

def phasePairBasis (n r x : ℕ) : Fin (n+n) → Fin 2 :=
  fun k => finTwoEquiv.symm (if k.val < n then r.testBit k.val else x.testBit (k.val-n))

def phasePairPrimitive {n : ℕ} (i j : Fin n) : QFTPrimitive (n+n) :=
  .controlledPhase (leftPhaseWire i) (rightPhaseWire j) (phasePairAngle q i j) (phaseWire_ne i j)

def phasePairCircuit {n : ℕ} (i j : Fin n) := (phasePairPrimitive q i j).circuit .empty

/-- The placed native word has pointwise exactly the intended diagonal.
Both basis states are expressed with the actual physical wire coordinates. -/
theorem phasePairCircuit_entry {n : ℕ} (i j : Fin n) (r x : ℕ)
    (out : Fin (n+n) → Fin 2) :
    ((phasePairCircuit q i j).matrix OracleModel.emptyInterpretation) out (phasePairBasis n r x) =
      if out = phasePairBasis n r x then phaseDigit q r x i j else 0 := by
  rw [phasePairCircuit, QFTPrimitive.qftPrimitive_circuit_matrix]
  change (UnitaryOperator.reindex (QuantumSignature.qubitsIndexEquiv (n+n)).symm
    (qftControlledPhaseOperator (leftPhaseWire i) (rightPhaseWire j) (phasePairAngle q i j))).val
      out (phasePairBasis n r x) = _
  rw [qftControlledPhaseOperator_coordinates, Matrix.diagonal_apply]
  by_cases ho : out = phasePairBasis n r x
  · subst out
    have hl : finTwoEquiv (phasePairBasis n r x (leftPhaseWire i)) = r.testBit i.val := by
      simp [phasePairBasis, leftPhaseWire, i.isLt]
    have hr : finTwoEquiv (phasePairBasis n r x (rightPhaseWire j)) = x.testBit j.val := by
      simp [phasePairBasis, rightPhaseWire]
    have ha : Complex.exp ((phasePairAngle q i j : ℂ) * Complex.I) =
        ZMod.stdAddChar ((2^i.val * 2^j.val : ℕ) : ZMod q) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
      unfold phasePairAngle
      push_cast
      congr 1
      ring
    simp [hl,hr,ha,phaseDigit]
  · simp [ho]

/-- The actual ordered public phase circuit list on the input and data bits. -/
def nativePublicPhaseWord (n : ℕ) := (publicPhasePairs n).map (fun ij => phasePairCircuit q ij.1 ij.2)

omit [NeZero q] in
/-- Each controlled phase emits three single-qubit phase gates and two CNOTs. -/
theorem phasePairCircuit_events {n : ℕ} (i j : Fin n) :
    (phasePairCircuit q i j).eventTrace.length = 5 := by
  rw [phasePairCircuit, QFTPrimitive.qftPrimitive_circuit_events]
  rfl

omit [NeZero q] in
/-- The whole emitted phase word has precisely five native gates per bit pair. -/
theorem nativePublicPhaseWord_events (n : ℕ) :
    ((nativePublicPhaseWord q n).map (fun c => c.eventTrace.length)).sum = 5*n^2 := by
  unfold nativePublicPhaseWord
  rw [List.map_map]
  change ((publicPhasePairs n).map (fun ij => (phasePairCircuit q ij.1 ij.2).eventTrace.length)).sum = _
  simp [phasePairCircuit_events, publicPhasePairs_count, Nat.mul_comm]

end
end PESS.QRACMPrepared
