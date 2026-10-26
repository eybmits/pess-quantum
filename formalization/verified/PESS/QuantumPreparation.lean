module

public import PESS.QuantumAmplification
public import PESS.AmplitudeLoading

@[expose] public section

/-!
# Preparation circuits, conjugated reflections, and actual amplification calls

The reflection used by the exact amplification semantics is derived from
an actual preparation unitary, its inverse, and a zero-basis phase flip.
The instruction list contains those operations explicitly; both its state
and its preparation/inverse/oracle call counts are proved.
-/

namespace PESS.QuantumPreparation

open scoped BigOperators
open QuantumAmplification

variable {X : Type*} [Fintype X]

/-- A finite linear unitary, with exact overlap preservation as its certificate. -/
structure Unitary (X : Type*) [Fintype X] where
  toLinearEquiv : State X ≃ₗ[ℂ] State X
  preserves_overlap : ∀ v w,
    overlap (toLinearEquiv v) (toLinearEquiv w) = overlap v w

instance : CoeFun (Unitary X) (fun _ => State X → State X) :=
  ⟨fun U => U.toLinearEquiv⟩

namespace Unitary

noncomputable def inverse (U : Unitary X) : Unitary X where
  toLinearEquiv := U.toLinearEquiv.symm
  preserves_overlap := by
    intro v w
    have h := U.preserves_overlap (U.toLinearEquiv.symm v) (U.toLinearEquiv.symm w)
    simpa using h.symm

noncomputable def identity : Unitary X where
  toLinearEquiv := LinearEquiv.refl ℂ (State X)
  preserves_overlap := by intro v w; rfl

/-- Execute U and then V. -/
noncomputable def comp (U V : Unitary X) : Unitary X where
  toLinearEquiv := U.toLinearEquiv.trans V.toLinearEquiv
  preserves_overlap := by intro v w; exact (V.preserves_overlap _ _).trans (U.preserves_overlap _ _)

theorem inverse_apply (U : Unitary X) (v : State X) : U.inverse (U v) = v :=
  U.toLinearEquiv.symm_apply_apply v

theorem apply_inverse (U : Unitary X) (v : State X) : U (U.inverse v) = v :=
  U.toLinearEquiv.apply_symm_apply v

theorem mass_preserved (U : Unitary X) (v : State X) : mass (U v) = mass v := by
  have h := U.preserves_overlap v v
  rw [overlap_self, overlap_self] at h
  exact_mod_cast h

end Unitary

/-- The actual controlled two-dimensional loading operation. -/
noncomputable def controlledLoad (a : X → ℂ) (v : State (X × Bool)) : State (X × Bool) :=
  fun x => if x.2 then a x.1 * v (x.1, false) +
    (AmplitudeLoading.remaining (a x.1) : ℂ) * v (x.1, true)
  else (AmplitudeLoading.remaining (a x.1) : ℂ) * v (x.1, false) -
    star (a x.1) * v (x.1, true)

theorem load_preserves_overlap (z : ℂ) (hz : Complex.normSq z ≤ 1)
    (u v : ℂ × ℂ) :
    star (AmplitudeLoading.load z u).1 * (AmplitudeLoading.load z v).1 +
      star (AmplitudeLoading.load z u).2 * (AmplitudeLoading.load z v).2 =
      star u.1 * v.1 + star u.2 * v.2 := by
  have ha : ((AmplitudeLoading.remaining z : ℂ)) ^ 2 + star z * z = 1 := by
    rw [mul_comm (star z) z, Complex.star_def, Complex.mul_conj]
    exact_mod_cast AmplitudeLoading.remaining_square hz
  calc
    _ = (((AmplitudeLoading.remaining z : ℂ)) ^ 2 + star z * z) *
        (star u.1 * v.1 + star u.2 * v.2) := by
      simp only [AmplitudeLoading.load, star_sub, star_add, star_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    _ = _ := by rw [ha, one_mul]

omit [Fintype X] in
theorem controlledLoad_inverse (a : X → ℂ) (ha : ∀ x, Complex.normSq (a x) ≤ 1)
    (v : State (X × Bool)) : controlledLoad (fun x => -a x) (controlledLoad a v) = v := by
  funext x
  rcases x with ⟨x, b⟩
  have h := AmplitudeLoading.load_inverse (ha x) (v (x, false), v (x, true))
  cases hb : b with
  | false =>
      have hf := congrArg Prod.fst h
      simpa only [controlledLoad, hb, Bool.false_eq_true, ↓reduceIte,
        AmplitudeLoading.load] using hf
  | true =>
      have hf := congrArg Prod.snd h
      simpa only [controlledLoad, hb, Bool.false_eq_true, ↓reduceIte,
        AmplitudeLoading.load] using hf

/-- Coherent loading is a verified unitary on the entire index/flag register. -/
noncomputable def controlledLoader (a : X → ℂ) (ha : ∀ x, Complex.normSq (a x) ≤ 1) :
    Unitary (X × Bool) where
  toLinearEquiv :=
    { toFun := controlledLoad a
      invFun := controlledLoad (fun x => -a x)
      left_inv := controlledLoad_inverse a ha
      right_inv := by
        intro v
        have h := controlledLoad_inverse (fun x => -a x) (by simpa using ha) v
        simpa only [neg_neg] using h
      map_add' := by
        intro u v
        funext x
        rcases x with ⟨x, b⟩
        cases b <;> simp only [controlledLoad, Bool.false_eq_true, ↓reduceIte, Pi.add_apply] <;> ring
      map_smul' := by
        intro c v
        funext x
        rcases x with ⟨x, b⟩
        cases b <;> simp only [controlledLoad, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] <;> ring }
  preserves_overlap := by
    intro u v
    change overlap (controlledLoad a u) (controlledLoad a v) = overlap u v
    unfold overlap
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Fintype.sum_bool]
    have h := load_preserves_overlap (a x) (ha x) (u (x, false), u (x, true))
      (v (x, false), v (x, true))
    simpa only [controlledLoad, Bool.false_eq_true, ↓reduceIte, AmplitudeLoading.load,
      add_comm] using h

theorem controlledLoader_apply (a : X → ℂ) (ha : ∀ x, Complex.normSq (a x) ≤ 1)
    (v : State (X × Bool)) : controlledLoader a ha v = controlledLoad a v := rfl

theorem controlledLoader_uniform (a : X → ℂ) (ha : ∀ x, Complex.normSq (a x) ≤ 1) (c : ℂ) :
    controlledLoader a ha (fun x => if x.2 then 0 else c) =
      fun x => if x.2 then a x.1 * c else (AmplitudeLoading.remaining (a x.1) : ℂ) * c := by
  funext x
  rcases x with ⟨x, b⟩
  cases b <;> simp [controlledLoader_apply, controlledLoad]

variable [DecidableEq X]

def ket (x : X) : State X := fun y => if y = x then 1 else 0

theorem overlap_ket (x : X) (v : State X) : overlap (ket x) v = v x := by
  simp [overlap, ket]

theorem ket_mass (x : X) : mass (ket x) = 1 := by
  simp [mass, ket]

/-- The actual phase operation: retain the selected zero basis and negate the rest. -/
def zeroPhase (x : X) (v : State X) : State X :=
  fun y => if y = x then v y else -v y

theorem zeroPhase_eq_reflection (x : X) (v : State X) :
    zeroPhase x v = sourceReflect (ket x) v := by
  unfold sourceReflect
  rw [overlap_ket]
  funext y
  by_cases h : y = x
  · simp [zeroPhase, ket, h]
    ring
  · simp [zeroPhase, ket, h]

/-- The source reflection is synthesized from preparation, zero phase, and inverse. -/
theorem reflection_from_preparation (U : Unitary X) (zero : X) (v : State X) :
    U (zeroPhase zero (U.inverse v)) = sourceReflect (U (ket zero)) v := by
  have hov : overlap (ket zero) (U.inverse v) = overlap (U (ket zero)) v := by
    have h := U.preserves_overlap (ket zero) (U.inverse v)
    rw [U.apply_inverse] at h
    exact h.symm
  rw [zeroPhase_eq_reflection, sourceReflect_eq, sourceReflect_eq]
  change U.toLinearEquiv ((2 * overlap (ket zero) (U.inverse v)) • ket zero - U.inverse v) = _
  rw [map_sub, map_smul, hov]
  change (2 * overlap (U (ket zero)) v) • U (ket zero) - U (U.inverse v) = _
  rw [U.apply_inverse]

inductive Instruction where
  | prepare | inversePrepare | zeroPhase | markPhase
  deriving DecidableEq

noncomputable def applyInstruction (U : Unitary X) (zero : X) (mark : X → Bool)
    (op : Instruction) (v : State X) : State X :=
  match op with
  | .prepare => U v
  | .inversePrepare => U.inverse v
  | .zeroPhase => zeroPhase zero v
  | .markPhase => phaseFlip mark v

noncomputable def execute (U : Unitary X) (zero : X) (mark : X → Bool)
    (code : List Instruction) (v : State X) : State X :=
  code.foldl (fun w op => applyInstruction U zero mark op w) v

def amplificationCode : ℕ → List Instruction
  | 0 => [.prepare]
  | n + 1 => amplificationCode n ++ [.markPhase, .inversePrepare, .zeroPhase, .prepare]

theorem execute_append (U : Unitary X) (zero : X) (mark : X → Bool)
    (a b : List Instruction) (v : State X) :
    execute U zero mark (a ++ b) v = execute U zero mark b (execute U zero mark a v) := by
  exact List.foldl_append

/-- The actual operation list has exactly the state used by the success proof. -/
theorem amplificationCode_executes (U : Unitary X) (zero : X) (mark : X → Bool) (n : ℕ) :
    execute U zero mark (amplificationCode n) (ket zero) =
      run (U (ket zero)) mark n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [amplificationCode, execute_append, ih]
      simp only [execute, List.foldl_cons, List.foldl_nil, applyInstruction]
      rw [reflection_from_preparation]
      rfl

theorem preparation_calls (n : ℕ) :
    (amplificationCode n).count Instruction.prepare = n + 1 := by
  induction n with
  | zero => simp [amplificationCode]
  | succ n ih => simp [amplificationCode, List.count_append, ih]

theorem inverse_preparation_calls (n : ℕ) :
    (amplificationCode n).count Instruction.inversePrepare = n := by
  induction n with
  | zero => simp [amplificationCode]
  | succ n ih => simp [amplificationCode, List.count_append, ih]

theorem zero_phase_calls (n : ℕ) :
    (amplificationCode n).count Instruction.zeroPhase = n := by
  induction n with
  | zero => simp [amplificationCode]
  | succ n ih => simp [amplificationCode, List.count_append, ih]

theorem mark_phase_calls (n : ℕ) :
    (amplificationCode n).count Instruction.markPhase = n := by
  induction n with
  | zero => simp [amplificationCode]
  | succ n ih => simp [amplificationCode, List.count_append, ih]

theorem amplificationCode_length (n : ℕ) : (amplificationCode n).length = 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [amplificationCode, ih]; omega

end PESS.QuantumPreparation
