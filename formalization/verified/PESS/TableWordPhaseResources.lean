module

public import PESS.TableWordPhase
public import PESS.TableWordQuantumResources

@[expose] public section

/-! Counters of the actual two hybrid code executions and native middle phase. -/

namespace PESS.TableWordPhaseResources

open TableWordProgram TableWordPhase

variable {w n m : ℕ} [NeZero w]

set_option maxHeartbeats 2500000

/-- Each term is the native event counter of a circuit actually called by
`TableWordPhase.phase`: compute, one addressed Z, compute. -/
noncomputable def nativeEvents (p : Program w n m) (selected : Fin m × Fin w) : ℕ :=
  TableWordQuantum.nativeEvents p (outputs selected) +
    (NativePhaseGate.zCircuit (0 : Fin 1)).eventCost.card +
    TableWordQuantum.nativeEvents p (outputs selected)

noncomputable def taggedNativeEvents (p : Program w n m) (selected : Fin m × Fin w) : ℕ :=
  TableWordQuantum.nativeEvents p (outputs selected) +
    NativeFlagTagPhase.circuit.eventCost.card +
    TableWordQuantum.nativeEvents p (outputs selected)

def tableReads (p : Program w n m) (selected : Fin m × Fin w) : ℕ :=
  TableWordQuantum.tableReads p (outputs selected) + TableWordQuantum.tableReads p (outputs selected)

def activeBits (p : Program w n m) (selected : Fin m × Fin w) : ℕ :=
  TableWordQuantum.activeBits p (outputs selected)

def taggedActiveBits (p : Program w n m) (selected : Fin m × Fin w) : ℕ :=
  TableWordQuantum.activeBits p (outputs selected) + NativeFlagTagPhase.physicalBits

theorem nativeEvents_eq (p : Program w n m) (selected : Fin m × Fin w) :
    nativeEvents p selected = 2 * TableWordQuantum.nativeEvents p (outputs selected) + 1 := by
  rw [nativeEvents, NativePhaseGate.zCircuit_events]
  omega

theorem tableReads_eq (p : Program w n m) (selected : Fin m × Fin w) :
    tableReads p selected = 4 * (compile p).tableReads := by
  simp only [tableReads, TableWordQuantum.tableReads_eq]
  omega

theorem nativeEvents_bound (p : Program w n m) (selected : Fin m × Fin w) :
    nativeEvents p selected ≤ 4000 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 5 := by
  have h := TableWordQuantum.nativeEvents_polynomial p (outputs selected)
  rw [nativeEvents_eq]
  nlinarith

theorem taggedNativeEvents_bound (p : Program w n m) (selected : Fin m × Fin w) :
    taggedNativeEvents p selected ≤ 4000 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 393 := by
  have h := TableWordQuantum.nativeEvents_polynomial p (outputs selected)
  have hp := NativeFlagTagPhase.circuit_event_bound
  unfold taggedNativeEvents
  nlinarith

theorem tableReads_bound (p : Program w n m) (selected : Fin m × Fin w) :
    tableReads p selected ≤ 4 * p.steps := by
  rw [tableReads_eq]
  exact Nat.mul_le_mul_left 4 (compile_tableReads p)

theorem activeBits_bound (p : Program w n m) (selected : Fin m × Fin w) :
    activeBits p selected ≤ 200 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 2 :=
  TableWordQuantum.activeBits_polynomial p (outputs selected)

theorem taggedActiveBits_bound (p : Program w n m) (selected : Fin m × Fin w) :
    taggedActiveBits p selected ≤ 200 * (m + 1) * (w + 1) ^ 2 * (p.steps + 1) + 54 := by
  have h := TableWordQuantum.activeBits_polynomial p (outputs selected)
  have ht := NativeFlagTagPhase.physicalBits_bound
  unfold taggedActiveBits
  omega

/-- Shared arithmetic lemma for concrete compact and bin code builders.
Its hypotheses concern their literal compiler counters, not an oracle cost. -/
theorem computeEvents_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hB : 1 ≤ B) (hm : m ≤ 28 * B) (hw : w ≤ B)
    (hc : (compile p).nativeEvents ≤ 65536 * B ^ 3) :
    TableWordQuantum.nativeEvents p (outputs selected) ≤ 131422 * B ^ 3 := by
  have hcopy := WordArithmeticNative.native_event_bound
    (WordArithmeticProgram.Program.done m) (outputs selected)
  simp only [WordArithmeticProgram.Program.steps, Nat.mul_zero, Nat.add_zero] at hcopy
  have hbits : m * w ≤ 28 * B ^ 2 := by
    calc
      _ ≤ (28 * B) * B := Nat.mul_le_mul hm hw
      _ = _ := by ring
  have h23 : B ^ 2 ≤ B ^ 3 := by
    have h := Nat.mul_le_mul_left (B ^ 2) hB
    nlinarith
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  rw [TableWordQuantum.nativeEvents_eq]
  nlinarith

theorem nativeEvents_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hB : 1 ≤ B) (hm : m ≤ 28 * B) (hw : w ≤ B)
    (hc : (compile p).nativeEvents ≤ 65536 * B ^ 3) :
    nativeEvents p selected ≤ 524288 * B ^ 3 := by
  have h := computeEvents_polynomial p selected B hB hm hw hc
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  rw [nativeEvents_eq]
  omega

theorem taggedNativeEvents_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hB : 1 ≤ B) (hm : m ≤ 28 * B) (hw : w ≤ B)
    (hc : (compile p).nativeEvents ≤ 65536 * B ^ 3) :
    taggedNativeEvents p selected ≤ 524288 * B ^ 3 := by
  have h := computeEvents_polynomial p selected B hB hm hw hc
  have ht := NativeFlagTagPhase.circuit_event_bound
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  unfold taggedNativeEvents
  omega

theorem tableReads_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hs : p.steps ≤ 26 * B) : tableReads p selected ≤ 104 * B := by
  have h := tableReads_bound p selected
  omega

theorem taggedActiveBits_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hB : 1 ≤ B) (hm : m ≤ 28 * B) (hw : w ≤ B)
    (hs : p.steps ≤ 26 * B) : taggedActiveBits p selected ≤ 32768 * B ^ 3 := by
  have h := TableWordQuantum.activeBits_bound p (outputs selected)
  have ht := NativeFlagTagPhase.physicalBits_bound
  have hlin : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hsq : (w + 1) ^ 2 ≤ 4 * B ^ 2 := by
    have hp := Nat.pow_le_pow_left (show w + 1 ≤ 2 * B by omega) 2
    nlinarith
  have hbits : m * w ≤ 28 * B ^ 2 := by
    calc
      _ ≤ (28 * B) * B := Nat.mul_le_mul hm hw
      _ = _ := by ring
  have hfactor : 4 * m * w + 3 + 129 * (w + 1) ^ 2 + w ≤ 632 * B ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul hfactor hs
  have h23 : B ^ 2 ≤ B ^ 3 := by
    have h := Nat.mul_le_mul_left (B ^ 2) hB
    nlinarith
  have h3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  unfold taggedActiveBits
  nlinarith

theorem activeBits_polynomial (p : Program w n m) (selected : Fin m × Fin w)
    (B : ℕ) (hB : 1 ≤ B) (hm : m ≤ 28 * B) (hw : w ≤ B)
    (hs : p.steps ≤ 26 * B) : activeBits p selected ≤ 32768 * B ^ 3 := by
  have h := taggedActiveBits_polynomial p selected B hB hm hw hs
  unfold taggedActiveBits activeBits at *
  omega

end PESS.TableWordPhaseResources
