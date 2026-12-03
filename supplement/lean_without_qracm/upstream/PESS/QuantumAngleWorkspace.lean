module

public import PESS.QuantumAngleEncoding

@[expose] public section

/-!
# Exact compute--rotate--uncompute semantics for the numerical loader

The rotation body is a literal fixed single-qubit/CNOT word. The finite
integer angle function is computed into a clean register and uncomputed.
The computational basis permutation below is the semantic interface that a
concrete reversible arithmetic program must implement; this module does not
assign a free or polynomial cost to that permutation.
-/

namespace PESS.QuantumAngleWorkspace

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumRotationExecution QuantumNumericLoader
open QuantumAngleCircuit QuantumAngleEncoding RationalComplex NumericClipping

variable {I : Type*} [Fintype I]

/-- XOR on the literal bounded binary integer register. -/
def wordXor {w : ℕ} (x y : Word w) : Word w :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

theorem wordXor_cancel {w : ℕ} (x y : Word w) : wordXor (wordXor x y) y = x := by
  apply Fin.ext
  simp only [wordXor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem wordXor_zero_left {w : ℕ} (y : Word w) : wordXor 0 y = y := by
  apply Fin.ext
  simp only [wordXor, Fin.val_zero, Nat.zero_xor]

/-- Exact basis semantics for computing a finite arithmetic output by XOR. -/
def computeBasis {w : ℕ} (f : I → Word w) (r : I × (Word w × Bool)) : I × (Word w × Bool) :=
  (r.1, wordXor r.2.1 (f r.1), r.2.2)

theorem computeBasis_involutive {w : ℕ} (f : I → Word w) :
    Function.Involutive (computeBasis f) := by
  intro r
  rcases r with ⟨i, w, b⟩
  simp only [computeBasis, wordXor_cancel]

def computeEquiv {w : ℕ} (f : I → Word w) : I × (Word w × Bool) ≃ I × (Word w × Bool) where
  toFun := computeBasis f
  invFun := computeBasis f
  left_inv := computeBasis_involutive f
  right_inv := computeBasis_involutive f

def computeState {w : ℕ} (f : I → Word w) (v : State (I × (Word w × Bool))) :
    State (I × (Word w × Bool)) := fun r => v (computeBasis f r)

theorem computeState_inverse {w : ℕ} (f : I → Word w) (v : State (I × (Word w × Bool))) :
    computeState f (computeState f v) = v := by
  funext r
  exact congrArg v (computeBasis_involutive f r)

theorem computeState_mass {w : ℕ} (f : I → Word w) (v : State (I × (Word w × Bool))) :
    mass (computeState f v) = mass v := by
  unfold mass computeState
  exact (computeEquiv f).sum_comp (fun r => Complex.normSq (v r))

/-- A background register may remain arbitrarily entangled throughout the gate word. -/
noncomputable def executeWithIndex {w : ℕ} (code : List (Gate w))
    (v : State (I × (Word w × Bool))) : State (I × (Word w × Bool)) :=
  fun r => QuantumAngleCircuit.execute code (fun wb => v (r.1, wb)) r.2

/-- Clean angle-register extension of an arbitrary joint input/flag state. -/
def zeroAngle {w : ℕ} (v : State (I × Bool)) : State (I × (Word w × Bool)) :=
  fun r => if r.2.1 = 0 then v (r.1, r.2.2) else 0

/-- The physical rotation body is fixed; only the finite arithmetic output changes. -/
noncomputable def runAngle (p : ℕ) (axis : Bool) (f : I → Word (width p))
    (v : State (I × (Word (width p) × Bool))) : State (I × (Word (width p) × Bool)) :=
  computeState f (executeWithIndex (angleCode p axis) (computeState f v))

/-- No garbage or data-dependent residual phase survives uncomputation. -/
theorem runAngle_zero (p : ℕ) (axis : Bool) (f : I → Word (width p))
    (v : State (I × Bool)) :
    runAngle p axis f (zeroAngle v) =
      zeroAngle (controlled axis
        (fun i => (((f i).val : ℝ) - offset p) / (2 : ℝ) ^ p) v) := by
  funext r
  rcases r with ⟨i, w, b⟩
  simp only [runAngle, computeState, executeWithIndex, computeBasis, angleCode_executes,
    controlled, zeroAngle, wordXor_cancel]
  by_cases hw : w = 0
  · subst w
    simp only [wordXor_zero_left, ↓reduceIte]
  · simp only [hw, ↓reduceIte]
    cases b <;> cases axis <;>
      simp [rotate, QuantumRotationDecomposition.rotateX, QuantumRotationDecomposition.rotateY]

/-- Reuse one finite scratch register for all three numerical rotations. -/
noncomputable def runLoader (p : ℕ) (b : I → Number)
    (v : State (I × (Word (width p) × Bool))) : State (I × (Word (width p) × Bool)) :=
  runAngle p false (fun i => alphaWord p (b i))
    (runAngle p true (fun i => betaWord p (b i))
      (runAngle p false (fun i => alphaWord p (b i)) v))

/-- The three literal bit-angle words refine the exact numerical loader used
in the verified sampler, while restoring the entire angle register to zero. -/
theorem runLoader_zero (p : ℕ) (b : I → Number)
    (hb : ∀ i, normSquare (b i) ≤ 4 / 9) (v : State (I × Bool)) :
    runLoader p b (zeroAngle v) = zeroAngle (QuantumNumericLoader.unitary p b v) := by
  simp only [runLoader, runAngle_zero, alphaWord_decodes p _ (hb _),
    betaWord_decodes p _ (hb _), QuantumNumericLoader.unitary_apply]
  rfl

/-- The three actual rotation bodies have this exact primitive-gate count.
The arithmetic compute/uncompute programs have separate, nonzero costs. -/
theorem loader_rotation_gate_count (p : ℕ) :
    (angleCode p false).length + (angleCode p true).length + (angleCode p false).length =
      24 * p + 123 := by
  simp only [angleCode_length]
  omega

end PESS.QuantumAngleWorkspace
