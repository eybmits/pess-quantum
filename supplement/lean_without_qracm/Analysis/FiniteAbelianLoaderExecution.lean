import Analysis.FiniteAbelianLoaderState
import Analysis.FiniteAbelianRankedMeasurement

/-! The amplified preparation executes three compiled rank-dependent angle
circuits on every call, including inverse preparation. The initializer's
validity flag is carried as a spectator of the rank-dependent arithmetic. -/
namespace PESS.FiniteAbelianLoaderExecution
open QuantumAmplification QuantumPreparation QuantumSourceCircuit QuantumPaddedExecution QuantumNumericLoader
open QuantumAngleWorkspace QuantumRotationExecution FiniteAbelianCoefficients FiniteAbelianUniform FiniteAbelianRankedSource
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

abbrev Rank := Fin (sourceDimension (order q))
abbrev Full := Reg q × Bool
def fiber (v : State (Full q)) (coin : Bool) : State (Rank q × Bool) :=
  fun x => v ((x.1,coin),x.2)

omit [∀ i,NeZero (q i)] in
private theorem fiber_rotation (v : State (Full q)) (coin axis : Bool) (f : Reg q → ℝ) :
    fiber q (controlled axis f v) coin = controlled axis (fun r => f (r,coin)) (fiber q v coin) := by
  funext x
  cases x with
  | mk r b => cases b <;> rfl

omit [∀ i,NeZero (q i)] in
private theorem fiber_loader (p : ℕ) (f : Reg q → RationalComplex.Number) (v : State (Full q)) (coin : Bool) :
    fiber q (unitary p f v) coin = unitary p (fun r => f (r,coin)) (fiber q v coin) := by
  simp only [unitary_apply,QuantumRotationExecution.loader,fiber_rotation]

omit [∀ i,NeZero (q i)] in
private theorem fiber_inverse (p : ℕ) (f : Reg q → RationalComplex.Number) (v : State (Full q)) (coin : Bool) :
    fiber q ((unitary p f).inverse v) coin = (unitary p (fun r => f (r,coin))).inverse (fiber q v coin) := by
  have h := fiber_loader q p f ((unitary p f).inverse v) coin
  rw [Unitary.apply_inverse] at h
  rw [h,Unitary.inverse_apply]

def entry (p B : ℕ) (r : Reg q) := (FiniteAbelianLoaderProgram.entryValue q d a p B r.1.val).value

def nativeLoad (p B : ℕ) (inverse : Bool) (v : State (Full q)) : State (Full q) :=
  fun x => FiniteAbelianLoaderState.loader q d a p B inverse (zeroAngle (fiber q v x.1.2)) (x.1.1,0,x.2)

theorem load_correct (p B : ℕ) (v : State (Full q)) :
    nativeLoad q d a p B false v = unitary p (entry q d a p B) v := by
  funext x
  have h := congrFun (fiber_loader q p (entry q d a p B) v x.1.2) (x.1.1,x.2)
  simpa only [nativeLoad,FiniteAbelianLoaderState.loader_zero,zeroAngle,ite_true,fiber,entry] using h.symm

theorem inverse_correct (p B : ℕ) (v : State (Full q)) :
    nativeLoad q d a p B true v = (unitary p (entry q d a p B)).inverse v := by
  funext x
  have h := congrFun (fiber_inverse q p (entry q d a p B) v x.1.2) (x.1.1,x.2)
  simpa only [nativeLoad,FiniteAbelianLoaderState.loader_inverse,zeroAngle,ite_true,fiber,entry] using h.symm

def prep (p B : ℕ) := (QuantumHadamard.liftLeft (initialization (order q))).comp (unitary p (entry q d a p B))

def instruction (p B : ℕ) (op : Instruction) (v : State (Full q)) : State (Full q) :=
  let u := QuantumHadamard.liftLeft (initialization (order q))
  match op with
  | .prepare => nativeLoad q d a p B false (u v)
  | .inversePrepare => u.inverse (nativeLoad q d a p B true v)
  | .zeroPhase => zeroPhase (init (order q),false) v
  | .markPhase => phaseFlip Prod.snd v

theorem instruction_correct (p B : ℕ) (op : Instruction) (v : State (Full q)) :
    instruction q d a p B op v = applyInstruction (prep q d a p B) (init (order q),false) Prod.snd op v := by
  cases op <;> simp only [instruction,load_correct,inverse_correct] <;> rfl

def execution (p B : ℕ) (ops : List Instruction) (v : State (Full q)) :=
  ops.foldl (fun u op => instruction q d a p B op u) v

theorem execution_correct (p B : ℕ) (ops : List Instruction) (v : State (Full q)) :
    execution q d a p B ops v = execute (prep q d a p B) (init (order q),false) Prod.snd ops v := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    change execution q d a p B ops (instruction q d a p B op v) = _
    rw [instruction_correct,ih]
    rfl

private def seed := QuantumHadamard.liftLeft (initialization (order q)) (ket (init (order q),false))

private theorem seed_off : fiber q (seed q) false = 0 := by
  funext x
  obtain ⟨r,b⟩ := x
  simp only [fiber,seed,QuantumHadamard.liftLeft_apply]
  cases b
  · have eq : (fun y : Reg q => ket (init (order q),false) (y,false))=ket (init (order q)) := by
      funext y; simp [ket]
    rw [eq,initialization_zero,state_at]
    rfl
  · have eq : (fun y : Reg q => ket (init (order q),false) (y,true))=0 := by funext y; simp [ket]
    rw [eq]
    exact congrFun ((initialization (order q)).toLinearEquiv.map_zero) _

theorem same_seed (p B : ℕ) :
    prep q d a p B (ket (init (order q),false)) =
      FiniteAbelianRankedSource.prepare q d a p B (ket (init (order q),false)) := by
  funext x
  rcases x with ⟨⟨r,c⟩,b⟩
  let f := entry q d a p B
  let g := FiniteAbelianRankedSource.entry q d a p B
  change fiber q (unitary p f (seed q)) c (r,b) = fiber q (unitary p g (seed q)) c (r,b)
  rw [fiber_loader,fiber_loader]
  cases c
  · rw [seed_off]
    change ((unitary p _).toLinearEquiv 0) _ = ((unitary p _).toLinearEquiv 0) _
    simp only [map_zero]
  · have eq : (fun r : Rank q => f (r,true))=fun r => g (r,true) := funext (FiniteAbelianNativeAngles.entry_value q d a p B)
    rw [eq]

theorem amplified (B j : ℕ) :
    execution q d a (FiniteAbelianNumericSource.precision B) B (amplificationCode j) (ket (init (order q),false)) =
    FiniteAbelianImplementation.state q d a B j := by
  rw [execution_correct,FiniteAbelianImplementation.state,amplificationCode_executes,amplificationCode_executes,same_seed]

end
end PESS.FiniteAbelianLoaderExecution
