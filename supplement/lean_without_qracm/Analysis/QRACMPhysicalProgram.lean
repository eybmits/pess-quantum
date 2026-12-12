import Analysis.QRACMPhysicalHistory

/-! Interpretation and pricing of the same amplification instruction list.
The two reflections use native circuits on a labelled padded register. -/
namespace PESS.QRACMPhysicalBudget
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {X : Type} [Fintype X] [DecidableEq X] {w : ℕ}

structure ProgramLayout (X : Type) (w : ℕ) where
  port : X → NativeZeroReflection.Logical w
  inj : Function.Injective port
  first : X
  atZero : port first = (0,false)

namespace ProgramLayout
variable (p : ProgramLayout X w)

def sign (x : X) := (p.port x).2

def reflect (v : State X) : State X :=
  NativeZeroReflection.run w (embedState p.port v) ∘ p.port

def mark (v : State X) : State X :=
  NativeZeroReflection.flagRun w (embedState p.port v) ∘ p.port

theorem reflect_eq (v : State X) : p.reflect v = zeroPhase p.first v := by
  funext x
  simp only [reflect,NativeZeroReflection.run_correct,Function.comp_apply,zeroPhase,
    ←p.atZero,p.inj.eq_iff,embedState_apply _ p.inj]

omit [DecidableEq X] in
theorem mark_eq (v : State X) : p.mark v = phaseFlip p.sign v := by
  funext x
  simp only [mark,NativeZeroReflection.flagRun_correct,Function.comp_apply,phaseFlip,sign,
    embedState_apply _ p.inj]
  split <;> simp_all

variable (forward backward : State X → State X)

def act : Instruction → State X → State X
  | .prepare => forward
  | .inversePrepare => backward
  | .markPhase => p.mark
  | .zeroPhase => p.reflect

def runList (code : List Instruction) (v : State X) :=
  code.foldl (fun u op => p.act forward backward op u) v

theorem runList_eq (U : Unitary X) (hf : ∀ v, forward v = U v)
    (hb : ∀ v, backward v = U.inverse v) (j : ℕ) :
    p.runList forward backward (amplificationCode j) (ket p.first) =
      run (U (ket p.first)) p.sign j := by
  have E : p.act forward backward = applyInstruction U p.first p.sign := by
    funext op v
    cases op
    · exact hf v
    · exact hb v
    · exact p.reflect_eq v
    · exact p.mark_eq v
  unfold runList
  rw [E]
  exact amplificationCode_executes _ _ _ _

end ProgramLayout

def charge (f b z m : ℕ) : Instruction → ℕ
  | .prepare => f
  | .inversePrepare => b
  | .zeroPhase => z
  | .markPhase => m

def events (w f b : ℕ) (ops : List Instruction) :=
  (ops.map (charge f b (NativeZeroReflection.circuit w).eventCost.card
    (NativeZeroReflection.flagCircuit w).eventCost.card)).sum

def reads (u : ℕ) (ops : List Instruction) := (ops.map (charge u u 0 0)).sum

theorem sum_charge (f b z m j : ℕ) :
    ((amplificationCode j).map (charge f b z m)).sum = (j+1)*f+j*b+j*(z+m) := by
  induction j with
  | zero => simp [amplificationCode,charge]
  | succ j ih =>
    rw [amplificationCode,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,charge]
    ring

theorem reads_eq (u j : ℕ) :
    reads u (amplificationCode j) = NumericSamplerResources.sourceCalls j*u := by
  rw [reads,sum_charge,NumericSamplerResources.sourceCalls_eq]
  ring

end
end PESS.QRACMPhysicalBudget
