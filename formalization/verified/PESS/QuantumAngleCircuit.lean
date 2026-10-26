module

public import PESS.QuantumNumericLoader
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Literal single-qubit and CNOT words for binary-controlled rotations

The angle register is a fixed-width binary integer. Every variable rotation
is expanded into constant-angle single-qubit rotations and CNOT gates whose
control is a literal bit of that register. The angle bits are never queried
through an unspecified predicate oracle.
-/

namespace PESS.QuantumAngleCircuit

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumRotationExecution QuantumNumericLoader
open QuantumHadamard

abbrev Word (w : ℕ) := Fin (2 ^ w)

/-- Every constructor is a one-qubit gate or a two-qubit CNOT. -/
inductive Gate (w : ℕ)
  | rotation (axis : Bool) (angle : ℝ)
  | hadamard
  | cnot (control : Fin w)

noncomputable def hadamardData {w : ℕ} (v : State (Word w × Bool)) : State (Word w × Bool) :=
  fun xb => if xb.2 then hscale * (v (xb.1, false) - v (xb.1, true))
    else hscale * (v (xb.1, false) + v (xb.1, true))

def cnotData {w : ℕ} (i : Fin w) (v : State (Word w × Bool)) : State (Word w × Bool) :=
  fun xb => v (xb.1, if xb.1.val.testBit i.val then !xb.2 else xb.2)

noncomputable def applyGate {w : ℕ} : Gate w → State (Word w × Bool) → State (Word w × Bool)
  | .rotation axis θ => controlled axis (fun _ => θ)
  | .hadamard => hadamardData
  | .cnot i => cnotData i

noncomputable def execute {w : ℕ} : List (Gate w) → State (Word w × Bool) → State (Word w × Bool)
  | [], v => v
  | g :: gs, v => execute gs (applyGate g v)

theorem execute_append {w : ℕ} (xs ys : List (Gate w)) (v : State (Word w × Bool)) :
    execute (xs ++ ys) v = execute ys (execute xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (applyGate g v)

/-- H-CNOT-H implements a controlled phase using exactly three primitive gates. -/
def phaseCode {w : ℕ} (i : Fin w) : List (Gate w) := [.hadamard, .cnot i, .hadamard]

noncomputable def phaseData {w : ℕ} (i : Fin w) (v : State (Word w × Bool)) : State (Word w × Bool) :=
  fun xb => if xb.1.val.testBit i.val && xb.2 then -v xb else v xb

theorem phaseCode_executes {w : ℕ} (i : Fin w) (v : State (Word w × Bool)) :
    execute (phaseCode i) v = phaseData i v := by
  funext xb
  rcases xb with ⟨x, b⟩
  cases b <;> cases hx : x.val.testBit i.val <;>
    simp only [phaseCode, execute, applyGate, hadamardData, cnotData, phaseData, hx,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.and_false, Bool.and_true, ↓reduceIte]
  all_goals ring_nf; rw [hscale_square]; ring

/-- Eight primitive gates implement one controlled rotation. -/
noncomputable def controlledCode {w : ℕ} (axis : Bool) (i : Fin w) (θ : ℝ) : List (Gate w) :=
  [.rotation axis (θ / 2)] ++ phaseCode i ++ [.rotation axis (-θ / 2)] ++ phaseCode i

theorem controlledCode_length {w : ℕ} (axis : Bool) (i : Fin w) (θ : ℝ) :
    (controlledCode axis i θ).length = 8 := rfl

/-- Conjugation by the phase flip reverses both rotation axes. -/
theorem phase_rotate_phase (axis : Bool) (θ : ℝ) (v : ℂ × ℂ) :
    let z : ℂ × ℂ := (v.1, -v.2)
    let r := rotate axis θ z
    (r.1, -r.2) = rotate axis (-θ) v := by
  cases axis <;> apply Prod.ext <;>
    simp only [rotate, QuantumRotationDecomposition.rotateX, QuantumRotationDecomposition.rotateY,
      Bool.false_eq_true, ↓reduceIte, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] <;> ring

theorem controlledCode_executes {w : ℕ} (axis : Bool) (i : Fin w) (θ : ℝ)
    (v : State (Word w × Bool)) :
    execute (controlledCode axis i θ) v =
      controlled axis (fun x => if x.val.testBit i.val then θ else 0) v := by
  simp only [controlledCode, execute_append, execute, applyGate, phaseCode_executes]
  funext xb
  rcases xb with ⟨x, b⟩
  cases hx : x.val.testBit i.val
  · have h := rotate_add axis (-θ / 2) (θ / 2) (v (x, false), v (x, true))
    have hz : -θ / 2 + θ / 2 = 0 := by ring
    rw [hz, rotate_zero] at h
    cases b
    · simpa only [controlled, phaseData, hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        rotate_zero] using congrArg Prod.fst h
    · simpa only [controlled, phaseData, hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        rotate_zero] using congrArg Prod.snd h
  · have h := phase_rotate_phase axis (-θ / 2) (rotate axis (θ / 2) (v (x, false), v (x, true)))
    have he : -(-θ / 2) = θ / 2 := by ring
    rw [he, rotate_add, show θ / 2 + θ / 2 = θ by ring] at h
    cases b
    · simpa only [controlled, phaseData, hx, Bool.true_and, Bool.false_eq_true, ↓reduceIte] using congrArg Prod.fst h
    · simpa only [controlled, phaseData, hx, Bool.true_and, Bool.false_eq_true, ↓reduceIte] using congrArg Prod.snd h


/-- A sequence of literal bit-controlled constant-angle words. -/
noncomputable def wordCode {w : ℕ} (axis : Bool) : List (Fin w × ℝ) → List (Gate w)
  | [] => []
  | (i, θ) :: rest => controlledCode axis i θ ++ wordCode axis rest

noncomputable def wordAngle {w : ℕ} (blocks : List (Fin w × ℝ)) (x : Word w) : ℝ :=
  (blocks.map (fun b => if x.val.testBit b.1.val then b.2 else 0)).sum

theorem wordCode_length {w : ℕ} (axis : Bool) (blocks : List (Fin w × ℝ)) :
    (wordCode axis blocks).length = 8 * blocks.length := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp [wordCode, controlledCode_length, ih]; omega

theorem wordCode_executes {w : ℕ} (axis : Bool) (blocks : List (Fin w × ℝ))
    (v : State (Word w × Bool)) :
    execute (wordCode axis blocks) v = controlled axis (wordAngle blocks) v := by
  induction blocks generalizing v with
  | nil => exact (controlled_zero axis v).symm
  | cons b bs ih =>
    rw [wordCode, execute_append, controlledCode_executes, ih, controlled_add]
    congr 1
    funext x
    simp only [wordAngle, List.map_cons, List.sum_cons]
    ring

/-- Binary positional weights reconstruct every integer in the register. -/
theorem binary_sum (w n : ℕ) (hn : n < 2 ^ w) :
    (∑ i : Fin w, if n.testBit i.val then 2 ^ i.val else 0) = n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ w ih =>
    have hdiv : n / 2 < 2 ^ w := by rw [pow_succ] at hn; omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ, pow_succ]
    have hs : (∑ i : Fin w, if (n / 2).testBit i.val then 2 ^ i.val * 2 else 0) =
        (∑ i : Fin w, if (n / 2).testBit i.val then 2 ^ i.val else 0) * 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      cases (n / 2).testBit i.val <;> simp
    rw [hs, ih _ hdiv, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    split_ifs with h
    · omega
    · have hm := Nat.mod_lt n (by decide : 0 < 2)
      omega

noncomputable def unsignedBlocks (w p : ℕ) : List (Fin w × ℝ) :=
  List.ofFn (fun i : Fin w => (i, (2 : ℝ) ^ i.val / (2 : ℝ) ^ p))

noncomputable def unsignedCode (w p : ℕ) (axis : Bool) : List (Gate w) :=
  wordCode axis (unsignedBlocks w p)

theorem unsignedCode_length (w p : ℕ) (axis : Bool) :
    (unsignedCode w p axis).length = 8 * w := by
  rw [unsignedCode, wordCode_length]
  simp [unsignedBlocks]

theorem unsigned_angle (w p : ℕ) (x : Word w) :
    wordAngle (unsignedBlocks w p) x = (x.val : ℝ) / (2 : ℝ) ^ p := by
  simp only [wordAngle, unsignedBlocks, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have he : (∑ i : Fin w, if x.val.testBit i.val then (2 : ℝ) ^ i.val else 0) = x.val := by
    exact_mod_cast binary_sum w x.val x.isLt
  calc
    _ = (∑ i : Fin w, if x.val.testBit i.val then (2 : ℝ) ^ i.val else 0) / (2 : ℝ) ^ p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      cases x.val.testBit i.val <;> simp
    _ = _ := by rw [he]

theorem unsignedCode_executes (w p : ℕ) (axis : Bool) (v : State (Word w × Bool)) :
    execute (unsignedCode w p axis) v =
      controlled axis (fun x => (x.val : ℝ) / (2 : ℝ) ^ p) v := by
  rw [unsignedCode, wordCode_executes]
  congr 1
  funext x
  exact unsigned_angle w p x

/-- An offset binary encoding handles signed angles without a sign-controlled oracle. -/
noncomputable def signedCode (w p offset : ℕ) (axis : Bool) : List (Gate w) :=
  [.rotation axis (-(offset : ℝ) / (2 : ℝ) ^ p)] ++ unsignedCode w p axis

theorem signedCode_length (w p offset : ℕ) (axis : Bool) :
    (signedCode w p offset axis).length = 8 * w + 1 := by
  simp [signedCode, unsignedCode_length, Nat.add_comm]

theorem signedCode_executes (w p offset : ℕ) (axis : Bool) (v : State (Word w × Bool)) :
    execute (signedCode w p offset axis) v =
      controlled axis (fun x => ((x.val : ℝ) - offset) / (2 : ℝ) ^ p) v := by
  rw [signedCode, execute_append, unsignedCode_executes]
  simp only [execute, applyGate, controlled_add]
  congr 1
  funext x
  ring

end PESS.QuantumAngleCircuit
