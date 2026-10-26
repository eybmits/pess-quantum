module

public import PESS.QuantumAngleWorkspace

@[expose] public section

/-!
# Inverses of literal rotation/CNOT gate words

The inverse program reverses gate order, negates every rotation angle, and
retains Hadamard and CNOT gates. Both inverse identities hold on arbitrary
amplitudes, including an arbitrarily entangled index register.
-/

namespace PESS.AngleCircuitInverse

open QuantumAmplification QuantumPreparation QuantumHadamard QuantumRotationExecution
open QuantumAngleCircuit QuantumAngleWorkspace QuantumNumericLoader

/-- Gatewise inversion preserves the native one- and two-qubit alphabet. -/
def inverseGate {w : ℕ} : Gate w → Gate w
  | .rotation axis angle => .rotation axis (-angle)
  | .hadamard => .hadamard
  | .cnot i => .cnot i

@[simp] theorem inverseGate_inverse {w : ℕ} (g : Gate w) :
    inverseGate (inverseGate g) = g := by
  cases g <;> simp only [inverseGate, neg_neg]

theorem apply_inverseGate {w : ℕ} (g : Gate w) (v : State (Word w × Bool)) :
    applyGate (inverseGate g) (applyGate g v) = v := by
  cases g with
  | rotation axis angle =>
    simp only [inverseGate, applyGate, controlled_add, neg_add_cancel]
    exact controlled_zero axis v
  | hadamard =>
    funext xb
    rcases xb with ⟨x, b⟩
    cases b <;>
      simp only [inverseGate, applyGate, hadamardData, Bool.false_eq_true, ↓reduceIte]
    all_goals ring_nf; rw [hscale_square]; ring
  | cnot i =>
    funext xb
    rcases xb with ⟨x, b⟩
    cases h : x.val.testBit i.val <;>
      simp [inverseGate, applyGate, cnotData, h]

/-- A concrete inverse gate word, with exactly the same number of gates. -/
def inverseCode {w : ℕ} (code : List (Gate w)) : List (Gate w) :=
  code.reverse.map inverseGate

@[simp] theorem inverseCode_nil {w : ℕ} : inverseCode ([] : List (Gate w)) = [] := rfl

@[simp] theorem inverseCode_cons {w : ℕ} (g : Gate w) (code : List (Gate w)) :
    inverseCode (g :: code) = inverseCode code ++ [inverseGate g] := by
  simp only [inverseCode, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem inverseCode_length {w : ℕ} (code : List (Gate w)) :
    (inverseCode code).length = code.length := by
  simp only [inverseCode, List.length_map, List.length_reverse]

@[simp] theorem inverseCode_inverse {w : ℕ} (code : List (Gate w)) :
    inverseCode (inverseCode code) = code := by
  simp only [inverseCode, ← List.map_reverse, List.reverse_reverse, List.map_map,
    Function.comp_def, inverseGate_inverse, List.map_id']

/-- Exact cancellation for every amplitude function, not only basis inputs. -/
theorem execute_inverse {w : ℕ} (code : List (Gate w)) (v : State (Word w × Bool)) :
    execute (inverseCode code) (execute code v) = v := by
  induction code generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [inverseCode_cons, QuantumAngleCircuit.execute_append, QuantumAngleCircuit.execute, ih]
    exact apply_inverseGate g v

theorem execute_inverse_right {w : ℕ} (code : List (Gate w)) (v : State (Word w × Bool)) :
    execute code (execute (inverseCode code) v) = v := by
  simpa only [inverseCode_inverse] using execute_inverse (inverseCode code) v

/-- Cancellation also holds when the index is entangled with the rotated
qubit and angle register. -/
theorem executeWithIndex_inverse {I : Type*} {w : ℕ} (code : List (Gate w))
    (v : State (I × (Word w × Bool))) :
    executeWithIndex (inverseCode code) (executeWithIndex code v) = v := by
  funext r
  exact congrFun (execute_inverse code (fun wb => v (r.1, wb))) r.2

theorem executeWithIndex_inverse_right {I : Type*} {w : ℕ} (code : List (Gate w))
    (v : State (I × (Word w × Bool))) :
    executeWithIndex code (executeWithIndex (inverseCode code) v) = v := by
  funext r
  exact congrFun (execute_inverse_right code (fun wb => v (r.1, wb))) r.2

end PESS.AngleCircuitInverse
