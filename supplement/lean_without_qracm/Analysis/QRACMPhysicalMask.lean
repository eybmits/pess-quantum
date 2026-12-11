import Analysis.QRACMPhysicalRouting
import Analysis.QRACMPhysicalWordBits

/-! Mask the validator's flag and name together. The same program works
on inactive arms even when their candidate name is arbitrary. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

variable (n : ℕ) [NeZero n]

def maskProgram : Program n 3 6 :=
  .step (.const 0) <| .step (.select 0 1 3) <| .step (.select 4 2 3) <| .done _

def maskRefs : Fin (1+n) → Fin 6 × Fin n :=
  Fin.addCases (fun _ => (4,⟨0,NeZero.pos n⟩)) (fun k => (5,k))

def maskGate := WordArithmeticNative.native (maskProgram n) (maskRefs n)
def maskBound := 12*(3*n+1+129*(n+1)^2)+2*(1+n)

theorem mask_limits : (maskGate n).eventCost.card ≤ maskBound n ∧
    wordBits (maskProgram n) (1+n) ≤ maskBound n := by
  have E := WordArithmeticNative.native_event_bound (maskProgram n) (maskRefs n)
  have W := word_bits (maskProgram n) (1+n)
  rw [show (maskProgram n).steps=3 by rfl] at E W
  unfold maskBound
  exact ⟨E.trans_eq (by ring),W.trans_eq (by ring)⟩

def maskPair (on valid : Bool) (value : BitVec n) :=
  let u : Fin 3 → BitVec n := ![booleanWord n on,booleanWord n valid,value]
  let v := (maskProgram n).eval u
  ((v 4).getLsbD 0,v 5)

theorem mask_correct (on valid : Bool) (value : BitVec n) :
    maskPair n on valid value =
      if on && valid then (true,value) else (false,0) := by
  have hb (b : Bool) : (booleanWord n b).getLsbD 0 = b := by cases b <;> simp [booleanWord,NeZero.pos n]
  cases on <;> cases valid <;> simp [maskPair,maskProgram,Program.eval,Op.eval,Fin.snoc,hb]
  rfl

theorem mask_output (on valid : Bool) (value : BitVec n) (k : Fin (1+n)) :
    let u : Fin 3 → BitVec n := ![booleanWord n on,booleanWord n valid,value]
    let p := maskPair n on valid value
    Std.Sat.AIG.denote (assignment u) ⟨(compiled (maskProgram n)).aig,
      WordArithmeticNative.refs (maskProgram n) (maskRefs n) k⟩ =
      Fin.addCases (fun _ : Fin 1 => p.1) (fun j : Fin n => p.2.getLsbD j.val) k := by
  dsimp only
  rw [WordArithmeticNative.output_denote]
  induction k using Fin.addCases <;> simp only [maskRefs,Fin.addCases_left,Fin.addCases_right,maskPair]

def guardCost (n : ℕ) := 12*(4*ticket n+1+602*(ticket n+1)^2)+2

omit [NeZero n] in
theorem decoder_limits (stride offset inner cap lo hi stage : ℕ) (s check : Bool) :
    let w := addressBits n
    let a := tapeArmProgram w stride offset inner cap
    let g := armGuard (ticket n) lo hi stage s check
    ((nativeTapeArm w stride offset inner cap).eventCost.card ≤ armEvents n ∧
      guardEvents (ticket n) lo hi stage s check ≤ guardCost n) ∧
    (wordBits a (4*w) ≤ armEvents n ∧ wordBits g 1 ≤ guardCost n) := by
  intro w a g
  have A := word_bits a (4*w)
  have G := word_bits g 1
  rw [show a.steps=11 by rfl] at A
  rw [show g.steps=14 by cases check <;> rfl] at G
  refine ⟨⟨nativeTapeArm_events ..,guard_bound ..⟩,A.trans_eq ?_,G.trans_eq ?_⟩
  · unfold armEvents w
    ring
  · unfold guardCost
    ring

end
end PESS.QRACMPhysicalBudget
