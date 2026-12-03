module

public import PESS.NumericAngles
public import PESS.QuantumRotationExecution
public import PESS.QuantumApproximateExecution

@[expose] public section

/-!
# A fully instantiated finite-arithmetic loader

Every complex coefficient and angle is represented by executable rational
arithmetic. The final angles are explicitly rounded to a dyadic grid. The
unitary is the concrete three-rotation word, with no assumed numerical
approximation oracle. Wrong scale guesses still produce unitary operations.
-/

namespace PESS.QuantumNumericLoader

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumRotationExecution
open QuantumRotationDecomposition RationalComplex NumericAngles NumericClipping

/-- Literal rational dyadic angles, suitable for a finite binary angle register. -/
def alphaDyadic (p : ℕ) (x : Number) : ℚ := RationalComplex.round p (alphaApprox p x)
def betaDyadic (p : ℕ) (x : Number) : ℚ := RationalComplex.round p (betaApprox p x)

theorem alphaDyadic_error (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(alphaDyadic p x : ℝ) - alpha (value x)| ≤ 5 * (1 / 2 : ℝ) ^ p := by
  have h₁ := RationalComplex.round_error p (alphaApprox p x)
  have h₂ := NumericAngles.alpha_error p x hx
  have ht := abs_sub_le (alphaDyadic p x : ℝ) (alphaApprox p x : ℝ) (alpha (value x))
  dsimp only [alphaDyadic] at ht ⊢
  linarith

theorem betaDyadic_error (p : ℕ) (x : Number) (hx : normSquare x ≤ 4 / 9) :
    |(betaDyadic p x : ℝ) - beta (value x)| ≤ 7 * (1 / 2 : ℝ) ^ p := by
  have h₁ := RationalComplex.round_error p (betaApprox p x)
  have h₂ := NumericAngles.beta_error p x hx
  have ht := abs_sub_le (betaDyadic p x : ℝ) (betaApprox p x : ℝ) (beta (value x))
  dsimp only [betaDyadic] at ht ⊢
  linarith

variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem controlled_zero (axis : Bool) (v : State (X × Bool)) :
    controlled axis (fun _ => 0) v = v := by
  funext xb
  rcases xb with ⟨x, b⟩
  cases b <;> simp [controlled, rotate_zero]

/-- A concrete controlled rotation is unitary on the whole computational basis. -/
noncomputable def rotationUnitary (axis : Bool) (θ : X → ℝ) : Unitary (X × Bool) :=
  QuantumQFT.ofMassPreservingEquiv
    { toFun := controlled axis θ
      invFun := controlled axis (fun x => -θ x)
      left_inv := by intro v; rw [controlled_add]; simp only [neg_add_cancel]; exact controlled_zero axis v
      right_inv := by intro v; rw [controlled_add]; simp only [add_neg_cancel]; exact controlled_zero axis v
      map_add' := by
        intro u v
        funext xb
        rcases xb with ⟨x, b⟩
        cases b <;> cases axis <;>
          simp only [controlled, rotate, Bool.false_eq_true, ↓reduceIte, rotateX, rotateY, Pi.add_apply] <;> ring
      map_smul' := by
        intro c v
        funext xb
        rcases xb with ⟨x, b⟩
        cases b <;> cases axis <;>
          simp only [controlled, rotate, Bool.false_eq_true, ↓reduceIte, rotateX, rotateY,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
    (controlled_mass axis θ)

noncomputable def unitary (p : ℕ) (b : X → Number) : Unitary (X × Bool) :=
  Unitary.comp (rotationUnitary false (fun x => (alphaDyadic p (b x) : ℝ)))
    (Unitary.comp (rotationUnitary true (fun x => (betaDyadic p (b x) : ℝ)))
      (rotationUnitary false (fun x => (alphaDyadic p (b x) : ℝ))))

theorem unitary_apply (p : ℕ) (b : X → Number) (v : State (X × Bool)) :
    unitary p b v = loader (fun x => (alphaDyadic p (b x) : ℝ))
      (fun x => (betaDyadic p (b x) : ℝ)) v := rfl

/-- Executable dyadic angle arithmetic costs at most 34 precision units in operator error. -/
theorem unitary_error (p : ℕ) (b : X → Number)
    (hb : ∀ x, normSquare (b x) ≤ 4 / 9) (v : State (X × Bool)) :
    ‖vector (unitary p b v - controlledLoad (fun x => value (b x)) v)‖ ≤
      34 * (1 / 2 : ℝ) ^ p * ‖vector v‖ := by
  have hnorm (x : X) : ‖value (b x)‖ ≤ 3 / 4 := (NumericAngles.value_bound _ (hb x)).trans (by norm_num)
  rw [unitary_apply, ← loader_exact _ hnorm]
  have h := loader_error (fun x => (alphaDyadic p (b x) : ℝ))
    (fun x => (betaDyadic p (b x) : ℝ)) (fun x => alpha (value (b x)))
    (fun x => beta (value (b x)))
    (5 * (1 / 2 : ℝ) ^ p) (7 * (1 / 2 : ℝ) ^ p) (by positivity) (by positivity)
    (fun x => alphaDyadic_error p (b x) (hb x)) (fun x => betaDyadic_error p (b x) (hb x)) v
  nlinarith

/-- Numerical coefficient evaluation and the complete angle word compose on arbitrary inputs. -/
theorem unitary_coefficient_error (p : ℕ) (a : X → ℂ) (b : X → Number)
    (ha : ∀ x, ‖a x‖ ≤ 3 / 4) (hb : ∀ x, normSquare (b x) ≤ 4 / 9)
    (hclose : ∀ x, ‖value (b x) - a x‖ ≤ (1 / 2 : ℝ) ^ p) (v : State (X × Bool)) :
    ‖vector (unitary p b v - controlledLoad a v)‖ ≤ 37 * (1 / 2 : ℝ) ^ p * ‖vector v‖ := by
  have h₁ := unitary_error p b hb v
  have h₂ := QuantumLoaderError.controlledLoad_norm_error (fun x => value (b x)) a
    ((1 / 2 : ℝ) ^ p) (by positivity)
    (fun x => (NumericAngles.value_bound _ (hb x)).trans (by norm_num)) ha hclose v
  have ht := norm_sub_le_norm_sub_add_norm_sub (vector (unitary p b v))
    (vector (controlledLoad (fun x => value (b x)) v)) (vector (controlledLoad a v))
  rw [← vector_sub, ← vector_sub, ← vector_sub] at ht
  linarith

end PESS.QuantumNumericLoader
