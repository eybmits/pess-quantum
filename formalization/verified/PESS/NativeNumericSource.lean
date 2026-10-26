module

public import PESS.NativeLoaderInverse
public import PESS.QuantumNumericCompact
public import PESS.NativeZeroReflection
public import PESS.NativeIndexUniform

@[expose] public section

/-!
# Native arithmetic in the numerical source and measured sampling law

Preparation and inverse preparation below execute the compiled numerical
loader on its clean subspace. The actual amplification instruction list uses
those implementations. Equality with the previously analysed state and
measurement law is proved, for every positive guessed scale.

The zero/flag reflections and the binary Hadamard/phase-estimation words use
their existing register semantics. Predicate/search compilation is a
separate part of the complete solver.
-/

namespace PESS.NativeNumericSource

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumAngleWorkspace
open QuantumPaddedExecution QuantumSourceCircuit QuantumExcessExecution
open DenseBin DenseAlgorithmLaw ProbabilisticControl
open QuantumMeasurementError QuantumUniformSolver

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

noncomputable def prepare (p B : ℕ) (v : State (Fin (sourceDimension q) × Bool)) :
    State (Fin (sourceDimension q) × Bool) :=
  fun x => NativeLoaderState.runLoader p B d a
    (zeroAngle (NativeIndexUniform.run q v)) (x.1, 0, x.2)

noncomputable def inversePrepare (p B : ℕ) (v : State (Fin (sourceDimension q) × Bool)) :
    State (Fin (sourceDimension q) × Bool) :=
  NativeIndexUniform.run q
    (fun x => NativeLoaderInverse.inverseRunLoader p B d a (zeroAngle v) (x.1, 0, x.2))

theorem prepare_correct (p B : ℕ) (hB : 0 < B)
    (v : State (Fin (sourceDimension q) × Bool)) :
    prepare d a p B v = QuantumNumericSource.preparation d a p B v := by
  funext x
  unfold prepare
  rw [NativeIndexUniform.run_correct]
  rw [NativeLoaderState.runLoader_zero p B hB d a]
  simp only [zeroAngle, ↓reduceIte]
  rfl

theorem inversePrepare_correct (p B : ℕ) (hB : 0 < B)
    (v : State (Fin (sourceDimension q) × Bool)) :
    inversePrepare d a p B v = (QuantumNumericSource.preparation d a p B).inverse v := by
  unfold inversePrepare
  rw [NativeIndexUniform.run_inverse]
  rw [NativeLoaderInverse.inverseRunLoader_zero p B hB d a]
  simp only [zeroAngle, ↓reduceIte]
  rfl

noncomputable def indexEquiv (q : ℕ) : Fin (sourceDimension q) ≃ Fin (2 ^ indexBits q) :=
  finCongr (indexBits_dimension q).symm

noncomputable def nativeZero (v : State (Fin (sourceDimension q) × Bool)) :
    State (Fin (sourceDimension q) × Bool) :=
  fun x => NativeZeroReflection.run (indexBits q)
    (fun y => v ((indexEquiv q).symm y.1, y.2)) (indexEquiv q x.1, x.2)

noncomputable def nativeFlag (v : State (Fin (sourceDimension q) × Bool)) :
    State (Fin (sourceDimension q) × Bool) :=
  fun x => NativeZeroReflection.flagRun (indexBits q)
    (fun y => v ((indexEquiv q).symm y.1, y.2)) (indexEquiv q x.1, x.2)

theorem nativeZero_correct (v : State (Fin (sourceDimension q) × Bool)) :
    nativeZero v = zeroPhase (0, false) v := by
  funext x
  rcases x with ⟨i, b⟩
  simp only [nativeZero, NativeZeroReflection.run_correct, zeroPhase, Equiv.symm_apply_apply]
  have he0 : indexEquiv q (0 : Fin (sourceDimension q)) = 0 := Fin.ext rfl
  have hx : (indexEquiv q i, b) = (0, false) ↔ (i, b) = (0, false) := by
    constructor
    · intro h
      have hi : i = 0 := (indexEquiv q).injective ((congrArg Prod.fst h).trans he0.symm)
      have hb : b = false := congrArg (fun z : Fin (2 ^ indexBits q) × Bool => z.2) h
      exact Prod.ext hi hb
    · intro h
      have hi : i = 0 := congrArg Prod.fst h
      have hb : b = false := congrArg Prod.snd h
      rw [hi, hb, he0]
  simp only [hx]

theorem nativeFlag_correct (v : State (Fin (sourceDimension q) × Bool)) :
    nativeFlag v = phaseFlip paddedFlag v := by
  funext x
  rcases x with ⟨i, b⟩
  simp only [nativeFlag, NativeZeroReflection.flagRun_correct, phaseFlip,
    Equiv.symm_apply_apply, paddedFlag]
  rfl

noncomputable def applyInstruction (p B : ℕ) (op : Instruction)
    (v : State (Fin (sourceDimension q) × Bool)) : State (Fin (sourceDimension q) × Bool) :=
  match op with
  | .prepare => prepare d a p B v
  | .inversePrepare => inversePrepare d a p B v
  | .zeroPhase => nativeZero v
  | .markPhase => nativeFlag v

theorem instruction_correct (p B : ℕ) (hB : 0 < B) (op : Instruction)
    (v : State (Fin (sourceDimension q) × Bool)) :
    applyInstruction d a p B op v = QuantumPreparation.applyInstruction
      (QuantumNumericSource.preparation d a p B) (0, false) paddedFlag op v := by
  cases op with
  | prepare => exact prepare_correct d a p B hB v
  | inversePrepare => exact inversePrepare_correct d a p B hB v
  | zeroPhase => exact nativeZero_correct v
  | markPhase => exact nativeFlag_correct v

noncomputable def execute (p B : ℕ) (instructions : List Instruction)
    (v : State (Fin (sourceDimension q) × Bool)) : State (Fin (sourceDimension q) × Bool) :=
  instructions.foldl (fun state op => applyInstruction d a p B op state) v

theorem execute_correct (p B : ℕ) (hB : 0 < B) (instructions : List Instruction)
    (v : State (Fin (sourceDimension q) × Bool)) :
    execute d a p B instructions v = QuantumPreparation.execute
      (QuantumNumericSource.preparation d a p B) (0, false) paddedFlag instructions v := by
  induction instructions generalizing v with
  | nil => rfl
  | cons op rest ih =>
      change execute d a p B rest (applyInstruction d a p B op v) = _
      rw [instruction_correct d a p B hB, ih]
      rfl

noncomputable def amplified (B j : ℕ) : State (Fin (sourceDimension q) × Bool) :=
  execute d a (QuantumNumericSampler.precision B) B (amplificationCode j) (ket (0, false))

theorem amplified_correct (B j : ℕ) (hB : 0 < B) :
    amplified d a B j = QuantumNumericSampler.amplified d a B j :=
  execute_correct d a _ B hB _ _

noncomputable def frequency (B j : ℕ) : State (ZMod q) :=
  extract (sourceDimension_bounds q).1 (amplified d a B j)

theorem frequency_correct (B j : ℕ) (hB : 0 < B) :
    frequency d a B j = QuantumNumericSampler.frequency d a B j := by
  rw [frequency, amplified_correct d a B j hB]
  rfl

noncomputable def residueWeight (B : ℕ) (r : ZMod q) : ℝ :=
  (∑ j ∈ Finset.range (naturalIterationCap B),
    QuantumMeasuredCollision.nativeMeasuredWeight (frequency d a B j) r) / naturalIterationCap B

theorem residueWeight_correct (B : ℕ) (hB : 0 < B) (r : ZMod q) :
    residueWeight d a B r = QuantumNumericSampler.residueWeight d a B r := by
  simp only [residueWeight, frequency_correct d a B _ hB, QuantumNumericSampler.residueWeight]

/-- Every actually executed scale is positive. Zero is a specified immediate
failure, so it requires no arithmetic range contract. -/
noncomputable def residueLaw (B : ℕ) : Law (Option (ZMod q)) :=
  if hB : 0 < B then
    { weight := fun o => match o with
        | none => 1 - ∑ r, residueWeight d a B r
        | some r => residueWeight d a B r
      weight_nonneg := by
        intro o
        cases o with
        | none =>
          simp only [residueWeight_correct d a B hB]
          exact sub_nonneg.mpr (QuantumNumericSampler.residueWeight_sum_le_one d a B)
        | some r =>
          change 0 ≤ residueWeight d a B r
          rw [residueWeight_correct d a B hB]
          exact QuantumNumericSampler.residueWeight_nonneg d a B r
      weight_sum := by rw [Fintype.sum_option]; ring }
  else failLaw

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A) (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem residueLaw_correct (B : ℕ) (hB : 0 < B) :
    residueLaw d a B = QuantumNumericCompact.residueLaw d a B := by
  apply law_ext
  funext o
  cases o <;>
    simp only [residueLaw, hB, ↓reduceDIte, QuantumNumericCompact.residueLaw,
      residueWeight_correct d a B hB]

end PESS.NativeNumericSource
