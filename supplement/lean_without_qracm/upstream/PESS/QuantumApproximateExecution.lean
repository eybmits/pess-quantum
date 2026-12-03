module

public import PESS.QuantumStateMetric
public import PESS.QuantumHadamard

@[expose] public section

/-!
# Perturbation of the actual preparation/reflection instruction word

A bound on the concrete preparation operator automatically bounds its
implemented inverse. The same explicit amplification code is then executed
with each preparation, inverse, and phase operation present. Its error is
controlled by its literal length, including every reflection call.
-/

namespace PESS.QuantumApproximateExecution

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric

variable {X : Type*} [Fintype X]

theorem unitary_norm (U : Unitary X) (v : State X) : ‖vector (U v)‖ = ‖vector v‖ :=
  applyUnitary_norm U (vector v)

theorem unitary_distance (U : Unitary X) (u v : State X) :
    ‖vector (U u - U v)‖ = ‖vector (u - v)‖ := by
  rw [← map_sub, unitary_norm]

/-- Taking the actual inverse does not enlarge the operator approximation error. -/
theorem inverse_error (U V : Unitary X) (ε : ℝ)
    (hclose : ∀ v, ‖vector (U v - V v)‖ ≤ ε * ‖vector v‖) (v : State X) :
    ‖vector (U.inverse v - V.inverse v)‖ ≤ ε * ‖vector v‖ := by
  have h := hclose (V.inverse v)
  rw [V.apply_inverse, unitary_norm] at h
  have hd := unitary_distance U (U.inverse v) (V.inverse v)
  rw [U.apply_inverse] at hd
  rw [← hd, vector_sub, norm_sub_rev, ← vector_sub]
  exact h

variable [DecidableEq X]

theorem instruction_mass (U : Unitary X) (zero : X) (mark : X → Bool)
    (op : Instruction) (v : State X) :
    mass (applyInstruction U zero mark op v) = mass v := by
  cases op with
  | prepare => exact U.mass_preserved v
  | inversePrepare => exact U.inverse.mass_preserved v
  | zeroPhase =>
    change mass (zeroPhase zero v) = mass v
    rw [zeroPhase_eq_reflection]
    exact sourceReflect_mass _ _ (ket_mass zero)
  | markPhase => exact phaseFlip_mass mark v

theorem instruction_sub (U : Unitary X) (zero : X) (mark : X → Bool)
    (op : Instruction) (u v : State X) :
    applyInstruction U zero mark op (u - v) =
      applyInstruction U zero mark op u - applyInstruction U zero mark op v := by
  cases op with
  | prepare => exact map_sub U.toLinearEquiv u v
  | inversePrepare => exact map_sub U.inverse.toLinearEquiv u v
  | zeroPhase =>
    funext x
    by_cases hx : x = zero <;> simp [applyInstruction, zeroPhase, hx]
    all_goals ring
  | markPhase =>
    funext x
    cases hm : mark x <;> simp [applyInstruction, phaseFlip, hm]
    all_goals ring

theorem instruction_norm (U : Unitary X) (zero : X) (mark : X → Bool)
    (op : Instruction) (v : State X) :
    ‖vector (applyInstruction U zero mark op v)‖ = ‖vector v‖ := by
  have h : ‖vector (applyInstruction U zero mark op v)‖ ^ 2 = ‖vector v‖ ^ 2 := by
    rw [vector_norm_sq, vector_norm_sq, instruction_mass]
  nlinarith [norm_nonneg (vector (applyInstruction U zero mark op v)), norm_nonneg (vector v)]

theorem instruction_distance (U : Unitary X) (zero : X) (mark : X → Bool)
    (op : Instruction) (u v : State X) :
    ‖vector (applyInstruction U zero mark op u - applyInstruction U zero mark op v)‖ =
      ‖vector (u - v)‖ := by
  rw [← instruction_sub, instruction_norm]

theorem instruction_error (U V : Unitary X) (zero : X) (mark : X → Bool) (ε : ℝ)
    (hε : 0 ≤ ε) (hclose : ∀ v, ‖vector (U v - V v)‖ ≤ ε * ‖vector v‖)
    (op : Instruction) (v : State X) :
    ‖vector (applyInstruction U zero mark op v - applyInstruction V zero mark op v)‖ ≤
      ε * ‖vector v‖ := by
  cases op with
  | prepare => exact hclose v
  | inversePrepare => exact inverse_error U V ε hclose v
  | zeroPhase => simpa [applyInstruction, vector] using mul_nonneg hε (norm_nonneg (vector v))
  | markPhase => simpa [applyInstruction, vector] using mul_nonneg hε (norm_nonneg (vector v))

theorem execute_mass (U : Unitary X) (zero : X) (mark : X → Bool)
    (code : List Instruction) (v : State X) :
    mass (execute U zero mark code v) = mass v := by
  induction code generalizing v with
  | nil => rfl
  | cons op code ih =>
    change mass (execute U zero mark code (applyInstruction U zero mark op v)) = _
    rw [ih, instruction_mass]

theorem execute_norm (U : Unitary X) (zero : X) (mark : X → Bool)
    (code : List Instruction) (v : State X) :
    ‖vector (execute U zero mark code v)‖ = ‖vector v‖ := by
  induction code generalizing v with
  | nil => rfl
  | cons op code ih =>
    change ‖vector (execute U zero mark code (applyInstruction U zero mark op v))‖ = _
    rw [ih, instruction_norm]

theorem execute_distance (U : Unitary X) (zero : X) (mark : X → Bool)
    (code : List Instruction) (u v : State X) :
    ‖vector (execute U zero mark code u - execute U zero mark code v)‖ = ‖vector (u - v)‖ := by
  induction code generalizing u v with
  | nil => rfl
  | cons op code ih =>
    change ‖vector (execute U zero mark code (applyInstruction U zero mark op u) -
      execute U zero mark code (applyInstruction U zero mark op v))‖ = _
    rw [ih, instruction_distance]

/-- A telescoping bound on the literal executed instruction list. -/
theorem execute_error (U V : Unitary X) (zero : X) (mark : X → Bool) (ε : ℝ)
    (hε : 0 ≤ ε) (hclose : ∀ v, ‖vector (U v - V v)‖ ≤ ε * ‖vector v‖)
    (code : List Instruction) (v : State X) :
    ‖vector (execute U zero mark code v - execute V zero mark code v)‖ ≤
      code.length * ε * ‖vector v‖ := by
  induction code generalizing v with
  | nil => simp [execute, vector]
  | cons op code ih =>
    have h₁ := instruction_error U V zero mark ε hε hclose op v
    have h₂ := ih (applyInstruction V zero mark op v)
    rw [instruction_norm] at h₂
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (vector (execute U zero mark code (applyInstruction U zero mark op v)))
      (vector (execute U zero mark code (applyInstruction V zero mark op v)))
      (vector (execute V zero mark code (applyInstruction V zero mark op v)))
    rw [← vector_sub, ← vector_sub, ← vector_sub, execute_distance] at ht
    change ‖vector (execute U zero mark (op :: code) v - execute V zero mark (op :: code) v)‖ ≤ _ at ht
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Preparation is called n+1 times and inverse preparation n times inside this same word. -/
theorem amplification_error (U V : Unitary X) (zero : X) (mark : X → Bool) (ε : ℝ)
    (hε : 0 ≤ ε) (hclose : ∀ v, ‖vector (U v - V v)‖ ≤ ε * ‖vector v‖) (n : ℕ) :
    ‖vector (execute U zero mark (amplificationCode n) (ket zero) -
      execute V zero mark (amplificationCode n) (ket zero))‖ ≤ (4 * n + 1) * ε := by
  have h := execute_error U V zero mark ε hε hclose (amplificationCode n) (ket zero)
  have hn : ‖vector (ket zero)‖ = 1 := by
    have hs : ‖vector (ket zero)‖ ^ 2 = 1 := by rw [vector_norm_sq, ket_mass]
    nlinarith [norm_nonneg (vector (ket zero))]
  rw [QuantumPreparation.amplificationCode_length, hn, mul_one] at h
  simpa using h

end PESS.QuantumApproximateExecution
