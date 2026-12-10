import Analysis.FiniteAbelianLoaderExecution
import Analysis.FiniteAbelianUniformExecution
import Analysis.FiniteAbelianLoaderCost

/-! The literal amplified source with native initialization, numerical
arithmetic and phase reflections. Its instruction costs refer to these calls. -/
namespace PESS.FiniteAbelianSourceGates
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumPaddedExecution QuantumSourceCircuit
open FiniteAbelianUniform FiniteAbelianRankedSource FiniteAbelianCoefficients FiniteAbelianLoaderExecution
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def uniform (inv : Bool) (v : State (Full q)) : State (Full q) :=
  fun x => FiniteAbelianUniformExecution.run (order q) inv (fun y => v (y,x.2)) x.1

theorem uniform_apply (v : State (Full q)) :
    uniform q false v=QuantumHadamard.liftLeft (initialization (order q)) v := by
  funext x
  rw [uniform,FiniteAbelianUniformExecution.run_apply,QuantumHadamard.liftLeft_apply]

theorem uniform_inverse (v : State (Full q)) :
    uniform q true v=(QuantumHadamard.liftLeft (initialization (order q))).inverse v := by
  funext x
  rw [uniform,FiniteAbelianUniformExecution.run_inverse]
  rfl

def name (x : Full q) : NativeZeroReflection.Logical (indexBits (order q)+1) :=
  (NativeZeroReflection.label (indexBits (order q)) (NativeIndexUniform.indexEquiv (order q) x.1.1,x.1.2),x.2)

omit [∀ i,NeZero (q i)] in
private theorem name_inj : Function.Injective (name q) := by
  rintro ⟨⟨j,c⟩,b⟩ ⟨⟨j',c'⟩,b'⟩ eq
  have he := NativeZeroReflection.label_injective _ (congrArg Prod.fst eq)
  have hj := (NativeIndexUniform.indexEquiv (order q)).injective (congrArg Prod.fst he)
  have hc := congrArg Prod.snd he
  have hb := congrArg Prod.snd eq
  exact Prod.ext (Prod.ext hj hc) hb

def phase (flag : Bool) (v : State (Full q)) : State (Full q) :=
  fun x => (if flag then NativeZeroReflection.flagRun else NativeZeroReflection.run)
    (indexBits (order q)+1) (embedState (name q) v) (name q x)

omit [∀ i,NeZero (q i)] in
theorem phase_flag (v : State (Full q)) : phase q true v=phaseFlip Prod.snd v := by
  funext x
  simp only [phase,ite_true,NativeZeroReflection.flagRun_correct,phaseFlip,embedState_apply _ (name_inj q)]
  rfl

omit [∀ i,NeZero (q i)] in
theorem phase_zero (v : State (Full q)) : phase q false v=zeroPhase (init (order q),false) v := by
  have h0 : name q (init (order q),false) = (0,false) := Prod.ext (NativeZeroReflection.label_zero _) rfl
  funext x
  simp only [phase,Bool.false_eq_true,ite_false,NativeZeroReflection.run_correct,zeroPhase,embedState_apply _ (name_inj q)]
  rw [←h0]
  simp only [(name_inj q).eq_iff]

def step (p B : ℕ) (op : Instruction) (v : State (Full q)) : State (Full q) :=
  match op with
  | .prepare => nativeLoad q d a p B false (uniform q false v)
  | .inversePrepare => uniform q true (nativeLoad q d a p B true v)
  | .zeroPhase => phase q false v
  | .markPhase => phase q true v

theorem step_correct (p B : ℕ) (op : Instruction) (v : State (Full q)) :
    step q d a p B op v = instruction q d a p B op v := by
  cases op <;> simp only [step,instruction,uniform_apply,uniform_inverse,phase_flag,phase_zero]

def execute (p B : ℕ) (ops : List Instruction) (v : State (Full q)) :=
  ops.foldl (fun u op => step q d a p B op u) v

theorem execute_correct (p B : ℕ) (ops : List Instruction) (v : State (Full q)) :
    execute q d a p B ops v=execution q d a p B ops v := by
  unfold execute FiniteAbelianLoaderExecution.execution
  simp_rw [step_correct]

def state (B j : ℕ) := execute q d a (FiniteAbelianNumericSource.precision B) B (amplificationCode j)
  (ket (init (order q),false))

theorem state_correct (B j : ℕ) : state q d a B j = FiniteAbelianImplementation.state q d a B j := by
  rw [state,execute_correct,FiniteAbelianLoaderExecution.amplified]

def angleEvents (p B : ℕ) (beta : Bool) :=
  (FiniteAbelianNativeAngles.circuit q d a p B (sourceDimension (order q)) beta).eventCost.card

def rotationEvents (p : ℕ) (inv axis : Bool) :=
  let c := QuantumAngleEncoding.angleCode p axis
  (if inv then AngleCircuitInverse.inverseCode c else c).length

def sourceCost (p B : ℕ) (inv : Bool) :=
  FiniteAbelianUniformExecution.cost (order q) inv+
  4*angleEvents q d a p B false+2*angleEvents q d a p B true+
  2*rotationEvents p inv false+rotationEvents p inv true

def stepCost (p B : ℕ) : Instruction → ℕ
  | .prepare => sourceCost q d a p B false
  | .inversePrepare => sourceCost q d a p B true
  | .zeroPhase => (NativeZeroReflection.circuit (indexBits (order q)+1)).eventCost.card
  | .markPhase => (NativeZeroReflection.flagCircuit (indexBits (order q)+1)).eventCost.card

def cost (B j : ℕ) := ((amplificationCode j).map (stepCost q d a (FiniteAbelianNumericSource.precision B) B)).sum

end
end PESS.FiniteAbelianSourceGates
