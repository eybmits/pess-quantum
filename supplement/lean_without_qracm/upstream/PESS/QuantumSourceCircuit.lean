module

public import PESS.QuantumHadamard
public import PESS.QuantumQFT
public import PESS.FourierEvaluation

@[expose] public section

/-!
# The padded source as an executed preparation unitary

The source used in the success proof is obtained by a literal sequence of
Hadamards followed by the checked controlled two-dimensional loader. Its
reflection is therefore the conjugation by this preparation, not a free
reflection oracle. The loader's coefficient arithmetic and efficient
arbitrary-modulus Fourier gate synthesis remain separate refinements.
-/

namespace PESS.QuantumSourceCircuit

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumPaddedExecution
open QuantumPreparation QuantumHadamard

/-- The actual number of index wires, including the one-element case. -/
def indexBits (q : ℕ) : ℕ := if q = 1 then 0 else Nat.log2 (q - 1) + 1

theorem indexBits_dimension (q : ℕ) : 2 ^ indexBits q = sourceDimension q := by
  by_cases h : q = 1 <;> simp [indexBits, sourceDimension, h]

/-- Binary-register Hadamards transported by the identity on index values. -/
noncomputable def indexUniform (q : ℕ) : Unitary (Fin (sourceDimension q)) :=
  reindex (finCongr (indexBits_dimension q)) (uniformUnitary (indexBits q))

theorem indexUniform_zero (q : ℕ) :
    indexUniform q (ket (0 : Fin (sourceDimension q))) =
      fun _ => (Real.sqrt (sourceDimension q) : ℂ)⁻¹ := by
  let e := finCongr (indexBits_dimension q)
  have hz : e (0 : Fin (2 ^ indexBits q)) = 0 := Fin.ext rfl
  have hk : (fun x => ket (0 : Fin (sourceDimension q)) (e x)) =
      ket (0 : Fin (2 ^ indexBits q)) := by
    funext x
    simp only [ket, ← hz, e.injective.eq_iff]
  funext y
  change uniformUnitary (indexBits q)
    (fun x => ket (0 : Fin (sourceDimension q)) (e x)) (e.symm y) = _
  rw [hk, uniformUnitary_zero]
  change (Real.sqrt (2 ^ indexBits q : ℕ) : ℂ)⁻¹ = _
  rw [indexBits_dimension]

section Generic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Preparation consists of the index preparation followed by controlled loading. -/
noncomputable def prepare (U : Unitary X) (a : X → ℂ)
    (ha : ∀ x, Complex.normSq (a x) ≤ 1) : Unitary (X × Bool) :=
  (liftLeft U).comp (controlledLoader a ha)

theorem uniform_with_zero_flag (U : Unitary X) (zero : X) (c : ℂ)
    (hU : U (ket zero) = fun _ => c) :
    liftLeft U (ket (zero, false)) = fun x => if x.2 then 0 else c := by
  funext x
  rcases x with ⟨x, b⟩
  rw [liftLeft_apply]
  cases b with
  | false =>
    have hk : (fun z => ket (zero, false) (z, false)) = ket zero := by
      funext z
      simp [ket]
    rw [hk, hU]
    rfl
  | true =>
    have hk : (fun z => ket (zero, false) (z, true)) = 0 := by
      funext z
      simp [ket]
    rw [hk]
    exact congrFun U.toLinearEquiv.map_zero x

theorem prepare_from_uniform (U : Unitary X) (zero : X) (c : ℂ)
    (hU : U (ket zero) = fun _ => c) (a : X → ℂ)
    (ha : ∀ x, Complex.normSq (a x) ≤ 1) :
    prepare U a ha (ket (zero, false)) =
      fun x => if x.2 then a x.1 * c else (AmplitudeLoading.remaining (a x.1) : ℂ) * c := by
  change controlledLoader a ha (liftLeft U (ket (zero, false))) = _
  rw [uniform_with_zero_flag U zero c hU]
  exact controlledLoader_uniform a ha c

end Generic

variable {q : ℕ} [NeZero q]

noncomputable def sourceCoefficients (E : ZMod q → ℂ) (B : ℝ) :
    Fin (sourceDimension q) → ℂ :=
  pad (fun r => clip (fourierAmplitudes E B r))

theorem sourceCoefficients_bound (E : ZMod q → ℂ) (B : ℝ)
    (j : Fin (sourceDimension q)) : Complex.normSq (sourceCoefficients E B j) ≤ 1 :=
  (source_coefficient_bound E B j).trans (by norm_num)

noncomputable def sourcePreparation (E : ZMod q → ℂ) (B : ℝ) :
    Unitary (Fin (sourceDimension q) × Bool) :=
  prepare (indexUniform q) (sourceCoefficients E B) (sourceCoefficients_bound E B)

/-- The source state in the probability proof is exactly the prepared state. -/
theorem sourcePreparation_zero (E : ZMod q → ℂ) (B : ℝ) :
    sourcePreparation E B (ket (0, false)) =
      source (R := sourceDimension q) E B := by
  rw [sourcePreparation, prepare_from_uniform _ _ _ (indexUniform_zero q)]
  funext x
  rcases x with ⟨x, b⟩
  cases b <;> simp [source, load, sourceCoefficients, AmplitudeLoading.remaining,
    div_eq_mul_inv]

/-- Exact implementation of every amplification iteration in the sampler. -/
theorem source_amplification_executes (E : ZMod q → ℂ) (B : ℝ) (n : ℕ) :
    execute (sourcePreparation E B) (0, false) paddedFlag
      (amplificationCode n) (ket (0, false)) =
    run (source (R := sourceDimension q) E B) paddedFlag n := by
  rw [amplificationCode_executes, sourcePreparation_zero]

/-- Prefix Fourier output is applied to the state produced by the actual code. -/
theorem source_output_executes (E : ZMod q → ℂ) (B : ℝ) (n : ℕ) :
    output (sourceDimension_bounds q).1
      (execute (sourcePreparation E B) (0, false) paddedFlag
        (amplificationCode n) (ket (0, false))) =
    output (sourceDimension_bounds q).1
      (run (source (R := sourceDimension q) E B) paddedFlag n) := by
  rw [source_amplification_executes]

/-- Counts refer to the explicit instruction list whose execution was just proved. -/
theorem source_amplification_calls (n : ℕ) :
    (amplificationCode n).count Instruction.prepare = n + 1 ∧
    (amplificationCode n).count Instruction.inversePrepare = n ∧
    (amplificationCode n).count Instruction.zeroPhase = n ∧
    (amplificationCode n).count Instruction.markPhase = n :=
  ⟨preparation_calls n, inverse_preparation_calls n, zero_phase_calls n, mark_phase_calls n⟩

section BoxEvaluation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The loaded amplitudes use the halving-recursion coefficient evaluation. -/
noncomputable def boxCoefficients (d : ι → ℕ) (a : ι → ZMod q) (B : ℝ) :
    Fin (sourceDimension q) → ℂ :=
  pad (fun k => clip (FourierEvaluation.coefficient d a k / (4 * B : ℂ)))

theorem boxCoefficients_correct (d : ι → ℕ) (a : ι → ZMod q) (B : ℝ) :
    boxCoefficients d a B =
      sourceCoefficients (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B := by
  funext j
  simp only [boxCoefficients, sourceCoefficients, FourierEvaluation.coefficient_correct,
    fourierAmplitudes]

/-- The exact preparation can therefore be driven by factorized evaluation. -/
theorem box_preparation_evaluated (d : ι → ℕ) (a : ι → ZMod q) (B : ℝ) :
    prepare (indexUniform q) (boxCoefficients d a B)
      (by rw [boxCoefficients_correct]; exact sourceCoefficients_bound _ B)
      (ket (0, false)) =
    source (R := sourceDimension q)
      (ExcessFourier.excessProfile (ExcessFourier.boxSum d a)) B := by
  rw [prepare_from_uniform _ _ _ (indexUniform_zero q)]
  funext x
  rcases x with ⟨x, b⟩
  cases b <;> simp [boxCoefficients_correct, sourceCoefficients, source, load,
    AmplitudeLoading.remaining, div_eq_mul_inv]

end BoxEvaluation

end PESS.QuantumSourceCircuit
