module

public import PESS.QuantumCleanCircuit

@[expose] public section

/-! # A concrete clean-register embedding

The physical layout is input bits, zero work bits, then output bits.
Every bit of the injection is specified; injectivity does not rely on a
workspace or state-preparation assumption.
-/

namespace PESS.CleanBitEmbedding

open BooleanCompiler QuantumCleanCircuit

def encode {n r : ℕ} (k : ℕ) (x : State n) (y : State r) : State (n + k + r) :=
  fromBits (n + k + r) fun i =>
    if i.val < n then x.val.testBit i.val
    else if i.val < n + k then false
    else y.val.testBit (i.val - (n + k))

theorem read_input {n r : ℕ} (k : ℕ) (x : State n) (y : State r) (i : Fin n) :
    read ⟨i.val, by omega⟩ (encode k x y) = read i x := by
  rw [encode, fromBits_read, ite_eq_left i.isLt]
  rfl

theorem clean {n r : ℕ} (k : ℕ) (x : State n) (y : State r) :
    CleanFrom n k (encode k x y) := by
  intro i hi hlo
  simp only [encode, fromBits_read]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem read_output {n r : ℕ} (k : ℕ) (x : State n) (y : State r) (i : Fin r) :
    read ⟨n + k + i.val, by omega⟩ (encode k x y) = read i y := by
  simp only [encode, fromBits_read]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, BooleanCompiler.read]

theorem injective (n k r : ℕ) :
    Function.Injective (fun xy : State n × State r => encode k xy.1 xy.2) := by
  intro x y h
  apply Prod.ext
  · apply state_ext
    intro i
    simpa only [read_input] using congrArg (read ⟨i.val, by omega⟩) h
  · apply state_ext
    intro i
    simpa only [read_output] using congrArg (read ⟨n + k + i.val, by omega⟩) h

theorem read_before {n r : ℕ} (k : ℕ) (x : State n) (y z : State r)
    (i : Fin (n + k + r)) (hi : i.val < n + k) :
    read i (encode k x y) = read i (encode k x z) := by
  simp only [encode, fromBits_read]
  by_cases hin : i.val < n
  · simp only [hin, ↓reduceIte]
  · simp only [hin, hi, ↓reduceIte]

end PESS.CleanBitEmbedding
