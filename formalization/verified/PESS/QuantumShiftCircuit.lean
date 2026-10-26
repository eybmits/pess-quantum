module

public import PESS.QuantumFourierMeasurement
public import PESS.QuantumNativeQFT
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Controlled modular powers in an explicit phase-estimation instruction list

The time value is decomposed into its actual binary bits. Exactly one
controlled modular translation per time wire realizes the controlled power;
the circuit does not enumerate all time values. Each translation is a
verified permutation unitary. Decomposition of modular arithmetic into a
fixed elementary gate basis is a further arithmetic-circuit refinement.
-/

namespace PESS.QuantumShiftCircuit

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumHadamard QuantumFourierMeasurement QuantumExcessExecution

variable {q : ℕ} [NeZero q] {T : Type*} [Fintype T]

/-- A modular translation controlled by the untouched time register. -/
noncomputable def controlledShift (a : T → ZMod q) : Unitary (ZMod q × T) where
  toLinearEquiv :=
    { toFun := fun v xt => v (xt.1 + a xt.2, xt.2)
      invFun := fun v xt => v (xt.1 - a xt.2, xt.2)
      left_inv := by intro v; funext xt; simp
      right_inv := by intro v; funext xt; simp
      map_add' := by intro u v; rfl
      map_smul' := by intro c v; rfl }
  preserves_overlap := by
    intro u v
    unfold overlap
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (f := fun x t => star (u (x, t)) * v (x, t))]
    apply Finset.sum_congr rfl
    intro t ht
    apply Fintype.sum_equiv (Equiv.addRight (a t))
    intro x
    rfl

theorem controlledShift_apply (a : T → ZMod q) (v : State (ZMod q × T)) (x : ZMod q) (t : T) :
    controlledShift a v (x, t) = v (x + a t, t) := rfl

/-- Executing the listed controlled translations adds their controls. -/
theorem run_controlledShifts (code : List (T → ZMod q)) (v : State (ZMod q × T))
    (x : ZMod q) (t : T) :
    runCircuit (code.map controlledShift) v (x, t) =
      v (x + (code.map (fun a => a t)).sum, t) := by
  induction code generalizing v x with
  | nil => simp [runCircuit]
  | cons a code ih =>
    simp only [List.map_cons, runCircuit, List.foldl_cons]
    change runCircuit (code.map controlledShift) (controlledShift a v) (x, t) = _
    rw [ih, controlledShift_apply]
    simp only [List.sum_cons]
    congr 2
    ring

theorem list_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- The literal binary expansion, proved for every bounded natural value. -/
theorem sum_bits (n m : ℕ) (hn : n < 2 ^ m) :
    (∑ i ∈ Finset.range m, if n.testBit i then 2 ^ i else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0]
  | succ m ih =>
    have hhalf : n / 2 < 2 ^ m := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [pow_succ] using hn
    rw [Finset.sum_range_succ']
    have ht (i : ℕ) :
        (if n.testBit (i + 1) then 2 ^ (i + 1) else 0) =
          2 * (if (n / 2).testBit i then 2 ^ i else 0) := by
      rw [Nat.testBit_succ, pow_succ]
      cases (n / 2).testBit i <;> simp [mul_comm]
    simp_rw [ht]
    rw [← Finset.mul_sum, ih _ hhalf, Nat.testBit_zero]
    have hmod := Nat.mod_lt n (by decide : 0 < 2)
    have hdecomp := Nat.mod_add_div n 2
    split <;> simp_all
    omega

/-- One elementary controlled modular-addition operation per time bit. -/
noncomputable def shiftCircuit (q m : ℕ) [NeZero q] : List (Unitary (ZMod q × ZMod (2 ^ m))) :=
  (List.range m).map (fun i => controlledShift (fun t : ZMod (2 ^ m) =>
    if t.val.testBit i then ((2 ^ i : ℕ) : ZMod q) else 0))

theorem shiftCircuit_length (m : ℕ) : (shiftCircuit q m).length = m := by
  simp [shiftCircuit]

/-- The explicit list realizes the complete controlled modular power. -/
theorem shiftCircuit_executes (m : ℕ) (v : State (ZMod q × ZMod (2 ^ m)))
    (x : ZMod q) (t : ZMod (2 ^ m)) :
    runCircuit (shiftCircuit q m) v (x, t) = v (x + (t.val : ZMod q), t) := by
  have hcode : shiftCircuit q m =
      ((List.range m).map (fun i => fun t : ZMod (2 ^ m) =>
        if t.val.testBit i then ((2 ^ i : ℕ) : ZMod q) else 0)).map controlledShift := by
    simp only [List.map_map, shiftCircuit, Function.comp_def]
  rw [hcode, run_controlledShifts]
  simp only [List.map_map, Function.comp_def]
  rw [list_sum_range]
  have hsum : (∑ i ∈ Finset.range m,
      if t.val.testBit i then ((2 ^ i : ℕ) : ZMod q) else 0) = (t.val : ZMod q) := by
    have hn := sum_bits t.val m t.val_lt
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) hn
    simpa only [Nat.cast_sum, apply_ite, Nat.cast_zero] using hc
  rw [hsum]


/-- Literal Hadamards on the binary time wires, in the cyclic-label representation. -/
noncomputable def timeUniform (m : ℕ) : Unitary (ZMod (2 ^ m)) :=
  reindex (ZMod.finEquiv (2 ^ m)).toEquiv (uniformUnitary m)

theorem timeUniform_zero (m : ℕ) :
    timeUniform m (ket (0 : ZMod (2 ^ m))) =
      fun _ => (Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹ := by
  let e := (ZMod.finEquiv (2 ^ m)).toEquiv
  have hz : e 0 = 0 := (ZMod.finEquiv (2 ^ m)).map_zero
  have hk : (fun x => ket (0 : ZMod (2 ^ m)) (e x)) = ket (0 : Fin (2 ^ m)) := by
    funext x
    simp only [ket, ← hz, e.injective.eq_iff]
  funext y
  change uniformUnitary m (fun x => ket (0 : ZMod (2 ^ m)) (e x)) (e.symm y) = _
  rw [hk, uniformUnitary_zero]

/-- An arbitrary data state with a zero time register. -/
def initialTime (m : ℕ) (v : State (ZMod q)) : State (ZMod q × ZMod (2 ^ m)) :=
  fun xt => if xt.2 = 0 then v xt.1 else 0

theorem prepare_time_uniform (m : ℕ) (v : State (ZMod q)) :
    liftRight (timeUniform m) (initialTime m v) =
      fun xt => v xt.1 / (Real.sqrt (2 ^ m : ℕ) : ℂ) := by
  funext xt
  rcases xt with ⟨x, t⟩
  rw [liftRight_apply]
  have hk : (fun t => initialTime m v (x, t)) = (v x) • ket (0 : ZMod (2 ^ m)) := by
    funext t
    simp [initialTime, ket]
  rw [hk]
  change (timeUniform m).toLinearEquiv ((v x) • ket 0) t = _
  rw [map_smul, timeUniform_zero]
  simp [div_eq_mul_inv]

theorem prepare_controlled_time (m : ℕ) (v : State (ZMod q)) :
    runCircuit (shiftCircuit q m) (liftRight (timeUniform m) (initialTime m v)) =
      timeState (M := 2 ^ m) v := by
  funext xt
  rcases xt with ⟨x, t⟩
  rw [shiftCircuit_executes, prepare_time_uniform]
  rfl

/-- A unitary certificate for the generated standard-gate native Fourier word. -/
noncomputable def nativeTimeFourier (m : ℕ) : Unitary (ZMod (2 ^ m)) :=
  QuantumQFT.ofMassPreservingEquiv
    { toFun := QuantumNativeQFT.nativeApply m
      invFun := QuantumQFT.forwardQFT
      left_inv := by
        intro v
        rw [QuantumNativeQFT.nativeApply_eq_inverseQFT]
        exact QuantumQFT.forward_inverse v
      right_inv := by
        intro v
        rw [QuantumNativeQFT.nativeApply_eq_inverseQFT]
        exact QuantumQFT.inverse_forward v
      map_add' := by
        intro u v
        simp only [QuantumNativeQFT.nativeApply_eq_inverseQFT, QuantumQFT.inverseQFT_add]
      map_smul' := by
        intro c v
        simp only [QuantumNativeQFT.nativeApply_eq_inverseQFT, inverseQFT_smul, RingHom.id_apply] }
    (by
      intro v
      change mass (QuantumNativeQFT.nativeApply m v) = mass v
      rw [QuantumNativeQFT.nativeApply_eq_inverseQFT]
      exact inverseQFT_mass v)

theorem nativeTimeFourier_apply (m : ℕ) (v : State (ZMod (2 ^ m))) :
    nativeTimeFourier m v = inverseQFT v :=
  QuantumNativeQFT.nativeApply_eq_inverseQFT m v

/-- Preparation, the m controlled powers, and the binary time-register inverse transform. -/
noncomputable def phaseCircuit (q m : ℕ) [NeZero q] : List (Unitary (ZMod q × ZMod (2 ^ m))) :=
  [liftRight (timeUniform m)] ++ shiftCircuit q m ++
    [liftRight (nativeTimeFourier m)]

/-- Exact refinement of the phase-output vector used by the measurement theorem. -/
theorem phaseCircuit_executes (m : ℕ) (v : State (ZMod q)) (x : ZMod q) (y : ZMod (2 ^ m)) :
    runCircuit (phaseCircuit q m) (initialTime m v) (x, y) = phaseOutput v y x := by
  simp only [phaseCircuit, runCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change liftRight (nativeTimeFourier m)
    (runCircuit (shiftCircuit q m) (liftRight (timeUniform m) (initialTime m v))) (x, y) = _
  rw [prepare_controlled_time, liftRight_apply, nativeTimeFourier_apply]
  rfl

/-- This is a macro-operation count; the time-uniform operation itself is m Hadamards. -/
theorem phaseCircuit_length (m : ℕ) : (phaseCircuit q m).length = m + 2 := by
  simp [phaseCircuit, shiftCircuit_length]

/-- The mixture identity now refers to the explicit preparation and controlled-power list. -/
theorem phaseCircuit_mixture (m : ℕ) (v : State (ZMod q)) (y : ZMod (2 ^ m)) :
    (∑ x : ZMod q, Complex.normSq (runCircuit (phaseCircuit q m) (initialTime m v) (x, y))) =
      ∑ r : ZMod q, Complex.normSq (inverseQFT v r) * Complex.normSq (phaseKernel r y) := by
  simp_rw [phaseCircuit_executes]
  exact phaseOutput_mixture v y

end PESS.QuantumShiftCircuit
