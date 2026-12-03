module

public import PESS.QuantumPreparation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Uniform state preparation by actual single-qubit Hadamards

The register is an explicit recursive product of Boolean wires. A circuit
contains one Hadamard operation per wire, and its recursive execution sends
the all-zero basis vector to the uniform vector. Product lifts retain the
unitary proof and do not duplicate gates across classical basis labels.
-/

namespace PESS.QuantumHadamard

open scoped BigOperators
open QuantumAmplification QuantumPreparation

noncomputable def hscale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem hscale_square : hscale ^ 2 = 1 / 2 := by
  have h : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h
  simp only [hscale, inv_pow, hc]
  norm_num

theorem hscale_star : star hscale = hscale := by simp [hscale]

noncomputable def hadamardOp (v : State Bool) : State Bool :=
  fun b => hscale * (if b then v false - v true else v false + v true)

theorem hadamardOp_inverse (v : State Bool) : hadamardOp (hadamardOp v) = v := by
  funext b
  cases b <;> simp only [hadamardOp, Bool.false_eq_true, ↓reduceIte]
  · calc
      _ = 2 * hscale ^ 2 * v false := by ring
      _ = _ := by rw [hscale_square]; ring
  · calc
      _ = 2 * hscale ^ 2 * v true := by ring
      _ = _ := by rw [hscale_square]; ring

noncomputable def hadamard : Unitary Bool where
  toLinearEquiv :=
    { toFun := hadamardOp
      invFun := hadamardOp
      left_inv := hadamardOp_inverse
      right_inv := hadamardOp_inverse
      map_add' := by
        intro u v
        funext b
        cases b <;> simp [hadamardOp] <;> ring
      map_smul' := by
        intro c v
        funext b
        cases b <;> simp [hadamardOp] <;> ring }
  preserves_overlap := by
    intro u v
    change overlap (hadamardOp u) (hadamardOp v) = overlap u v
    simp only [overlap, Fintype.sum_bool, hadamardOp, Bool.false_eq_true,
      ↓reduceIte, star_mul, star_sub, star_add, hscale_star]
    calc
      _ = 2 * hscale ^ 2 * (star (u true) * v true + star (u false) * v false) := by ring
      _ = _ := by rw [hscale_square]; ring

theorem hadamard_zero (b : Bool) : hadamard (ket false) b = hscale := by
  cases b <;> simp [hadamard, hadamardOp, ket]

section Lifts

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def liftRight (U : Unitary Y) : Unitary (X × Y) where
  toLinearEquiv :=
    { toFun := fun v xy => U (fun y => v (xy.1, y)) xy.2
      invFun := fun v xy => U.inverse (fun y => v (xy.1, y)) xy.2
      left_inv := by
        intro v
        funext xy
        exact congrFun (U.inverse_apply (fun y => v (xy.1, y))) xy.2
      right_inv := by
        intro v
        funext xy
        exact congrFun (U.apply_inverse (fun y => v (xy.1, y))) xy.2
      map_add' := by
        intro u v
        funext xy
        exact congrFun (U.toLinearEquiv.map_add (fun y => u (xy.1, y)) (fun y => v (xy.1, y))) xy.2
      map_smul' := by
        intro c v
        funext xy
        exact congrFun (U.toLinearEquiv.map_smul c (fun y => v (xy.1, y))) xy.2 }
  preserves_overlap := by
    intro u v
    simp only [overlap, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x hx
    exact U.preserves_overlap (fun y => u (x, y)) (fun y => v (x, y))

noncomputable def liftLeft (U : Unitary X) : Unitary (X × Y) where
  toLinearEquiv :=
    { toFun := fun v xy => U (fun x => v (x, xy.2)) xy.1
      invFun := fun v xy => U.inverse (fun x => v (x, xy.2)) xy.1
      left_inv := by
        intro v
        funext xy
        exact congrFun (U.inverse_apply (fun x => v (x, xy.2))) xy.1
      right_inv := by
        intro v
        funext xy
        exact congrFun (U.apply_inverse (fun x => v (x, xy.2))) xy.1
      map_add' := by
        intro u v
        funext xy
        exact congrFun (U.toLinearEquiv.map_add (fun x => u (x, xy.2)) (fun x => v (x, xy.2))) xy.1
      map_smul' := by
        intro c v
        funext xy
        exact congrFun (U.toLinearEquiv.map_smul c (fun x => v (x, xy.2))) xy.1 }
  preserves_overlap := by
    intro u v
    simp only [overlap, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => star (u (x, y)) * v (x, y))]
    apply Finset.sum_congr rfl
    intro y hy
    exact U.preserves_overlap (fun x => u (x, y)) (fun x => v (x, y))

theorem liftRight_apply (U : Unitary Y) (v : State (X × Y)) (x : X) (y : Y) :
    liftRight U v (x, y) = U (fun z => v (x, z)) y := rfl

theorem liftLeft_apply (U : Unitary X) (v : State (X × Y)) (x : X) (y : Y) :
    liftLeft U v (x, y) = U (fun z => v (z, y)) x := rfl

end Lifts

@[reducible] def Register : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Register n

instance registerFintype : (n : ℕ) → Fintype (Register n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := registerFintype n; inferInstanceAs (Fintype (Bool × Register n))

instance registerDecidableEq : (n : ℕ) → DecidableEq (Register n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := registerDecidableEq n; inferInstanceAs (DecidableEq (Bool × Register n))

def zero : (n : ℕ) → Register n
  | 0 => ()
  | n + 1 => (false, zero n)

theorem register_card (n : ℕ) : Fintype.card (Register n) = 2 ^ n := by
  induction n with
  | zero => change Fintype.card Unit = 1; exact Fintype.card_unique
  | succ n ih =>
      change Fintype.card (Bool × Register n) = _
      rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
      omega

noncomputable def circuit : (n : ℕ) → List (Unitary (Register n))
  | 0 => []
  | n + 1 => (circuit n).map liftRight ++ [liftLeft hadamard]

noncomputable def runCircuit {X : Type*} [Fintype X]
    (code : List (Unitary X)) (v : State X) : State X := code.foldl (fun state U => U state) v

theorem circuit_length (n : ℕ) : (circuit n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((circuit n).map (@liftRight Bool (Register n) _ _) ++ [liftLeft hadamard]).length = _
      rw [List.length_append, List.length_map, ih]
      rfl

theorem runCircuit_right {X Y : Type*} [Fintype X] [Fintype Y]
    (code : List (Unitary Y)) (v : State (X × Y)) (x : X) :
    (fun y => runCircuit (code.map liftRight) v (x, y)) =
      runCircuit code (fun y => v (x, y)) := by
  induction code generalizing v with
  | nil => rfl
  | cons U us ih =>
      simp only [List.map_cons, runCircuit, List.foldl_cons]
      exact ih (liftRight U v)

theorem runCircuit_smul {X : Type*} [Fintype X]
    (code : List (Unitary X)) (c : ℂ) (v : State X) :
    runCircuit code (c • v) = c • runCircuit code v := by
  induction code generalizing v with
  | nil => rfl
  | cons U us ih =>
      simp only [runCircuit, List.foldl_cons]
      rw [U.toLinearEquiv.map_smul]
      exact ih _

/-- One Hadamard per wire prepares the uniform amplitudes by actual execution. -/
theorem circuit_prepares_uniform (n : ℕ) :
    runCircuit (circuit n) (ket (zero n)) = fun _ => hscale ^ n := by
  induction n with
  | zero =>
      funext x
      cases x
      change (if (() : Unit) = () then (1 : ℂ) else 0) = 1
      simp
  | succ n ih =>
      funext xy
      rcases xy with ⟨b, y⟩
      rw [circuit, runCircuit, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, liftLeft_apply]
      have hrow (c : Bool) :
          (fun z => ket (zero (n + 1)) (c, z)) =
            (if c then 0 else 1 : ℂ) • ket (zero n) := by
        funext z
        cases c <;> simp [ket, zero]
      have heval (c : Bool) :
          runCircuit ((circuit n).map liftRight) (ket (zero (n + 1))) (c, y) =
            (if c then 0 else 1 : ℂ) * hscale ^ n := by
        have h := congrFun (runCircuit_right (circuit n) (ket (zero (n + 1))) c) y
        rw [hrow, runCircuit_smul, ih] at h
        exact h
      change hadamard (fun c => runCircuit ((circuit n).map liftRight)
        (ket (zero (n + 1))) (c, y)) b = _
      simp only [hadamard, heval]
      cases b <;> simp [hadamardOp, pow_succ, mul_comm]


/-- Compose the listed operations in their actual execution order. -/
noncomputable def combined {X : Type*} [Fintype X] : List (Unitary X) → Unitary X
  | [] => Unitary.identity
  | U :: us => U.comp (combined us)

theorem combined_executes {X : Type*} [Fintype X]
    (code : List (Unitary X)) (v : State X) : combined code v = runCircuit code v := by
  induction code generalizing v with
  | nil => rfl
  | cons U us ih => exact ih (U v)

/-- The bit index is explicit, with the first Boolean as the high binary bit. -/
def wireIndex : (n : ℕ) → Register n ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by norm_num⟩
      invFun := fun _ => ()
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by
        intro x
        apply Fin.ext
        have hx := x.isLt
        norm_num at hx ⊢ }
  | n + 1 => (Equiv.prodCongr finTwoEquiv.symm (wireIndex n)).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ]; omega)))

theorem wireIndex_zero (n : ℕ) : (wireIndex n (zero n)).val = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [wireIndex, zero, finProdFinEquiv, finTwoEquiv, ih]

/-- Transport through an explicit basis permutation; no matrix enumeration. -/
noncomputable def reindex {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (U : Unitary X) : Unitary Y where
  toLinearEquiv :=
    { toFun := fun v y => U (fun x => v (e x)) (e.symm y)
      invFun := fun v y => U.inverse (fun x => v (e x)) (e.symm y)
      left_inv := by
        intro v
        funext y
        simpa only [e.symm_apply_apply, e.apply_symm_apply]
          using congrFun (U.inverse_apply (fun x => v (e x))) (e.symm y)
      right_inv := by
        intro v
        funext y
        simpa only [e.symm_apply_apply, e.apply_symm_apply]
          using congrFun (U.apply_inverse (fun x => v (e x))) (e.symm y)
      map_add' := by
        intro u v
        funext y
        exact congrFun (U.toLinearEquiv.map_add (fun x => u (e x)) (fun x => v (e x))) (e.symm y)
      map_smul' := by
        intro c v
        funext y
        exact congrFun (U.toLinearEquiv.map_smul c (fun x => v (e x))) (e.symm y) }
  preserves_overlap := by
    intro u v
    change (∑ y, star (U (fun x => u (e x)) (e.symm y)) *
      U (fun x => v (e x)) (e.symm y)) = overlap u v
    calc
      _ = overlap (U (fun x => u (e x))) (U (fun x => v (e x))) :=
        e.symm.sum_comp (fun x => star (U (fun x => u (e x)) x) * U (fun x => v (e x)) x)
      _ = overlap (fun x => u (e x)) (fun x => v (e x)) := U.preserves_overlap _ _
      _ = _ := e.sum_comp (fun y => star (u y) * v y)

theorem reindex_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (U : Unitary X) (v : State Y) (y : Y) :
    reindex e U v y = U (fun x => v (e x)) (e.symm y) := rfl

noncomputable def uniformUnitary (n : ℕ) : Unitary (Fin (2 ^ n)) :=
  reindex (wireIndex n) (combined (circuit n))

theorem hscale_power (n : ℕ) : hscale ^ n = (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ := by
  have hs : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  simp only [hscale, inv_pow, Nat.cast_pow, Nat.cast_ofNat, hs, Complex.ofReal_pow]

/-- An n-Hadamard preparation, reindexed by its literal binary value. -/
theorem uniformUnitary_zero (n : ℕ) :
    uniformUnitary n (ket (0 : Fin (2 ^ n))) =
      fun _ => (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ := by
  have hz : wireIndex n (zero n) = 0 := Fin.ext (wireIndex_zero n)
  have hk : (fun x => ket (0 : Fin (2 ^ n)) (wireIndex n x)) = ket (zero n) := by
    funext x
    simp only [ket]
    simp only [← hz, (wireIndex n).injective.eq_iff]
  funext y
  simp only [uniformUnitary, reindex_apply, hk, combined_executes, circuit_prepares_uniform,
    hscale_power]

end PESS.QuantumHadamard
