import Analysis.FiniteAbelianWordAction
import Analysis.FiniteAbelianUniform
import PESS.NativeZeroReflection

/-! A threshold comparator, eight public rotations/Hadamards/CNOTs, and
uncomputation implement the public non-dyadic interval preparation. -/
namespace PESS.FiniteAbelianUniformGates
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit QuantumAngleCircuit
open QuantumAngleWorkspace QuantumCleanCircuit QuantumRotationExecution QuantumRotationDecomposition
open FiniteAbelianUniform WordArithmeticProgram QuantumAlg
noncomputable section
set_option maxHeartbeats 1500000
variable (Q : ℕ) [NeZero Q]

abbrev rank := Fin (sourceDimension Q)
def w := indexBits Q + 1
instance : NeZero (w Q) := ⟨by unfold w; omega⟩
def program : Program (w Q) 1 3 := .step (.const (.ofNat (w Q) Q)) (.step (.less 0 1) (.done 3))
def targets : Fin 1 → Fin 3 × Fin (w Q) := fun _ => (2,0)
def input (j : rank Q) : Fin 1 → BitVec (w Q) := fun _ => .ofNat (w Q) j.val

omit [NeZero Q] in
private theorem capacity : sourceDimension Q<2^w Q := by
  rw [←indexBits_dimension,w,pow_succ]; have h : 0<2^indexBits Q := by positivity
  omega

omit [NeZero Q] in
private theorem inj : Function.Injective (input Q) := by
  intro i j h
  have he := congrArg (fun f => (f (0:Fin 1)).toNat) h
  have hr : sourceDimension Q<2^w Q := by
    rw [←indexBits_dimension,w,pow_succ]; have hp : 0<2^indexBits Q := by positivity
    omega
  apply Fin.ext
  simpa [input,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (i.isLt.trans hr),Nat.mod_eq_of_lt (j.isLt.trans hr)] using he

def marker := FiniteAbelianWordAction.outWord (program Q) (targets Q) (input Q)

theorem marker_bit (j : rank Q) : (marker Q j).val.testBit 0=decide (j.val<Q) := by
  have h := fromBits_read 1 (fun t => ((program Q).eval (input Q j) ((targets Q t).1)).getLsbD ((targets Q t).2.val)) (0:Fin 1)
  change (marker Q j).val.testBit 0=_ at h
  rw [h]
  have eval' : (program Q).eval (input Q j) 2=booleanWord (w Q) ((input Q j 0).ult (.ofNat (w Q) Q)) := by
    simp [program,Program.eval,Op.eval,Fin.snoc]
  have hbool (b : Bool) : (booleanWord (w Q) b).getLsbD 0 = b := by cases b <;> simp [booleanWord,w]
  have jfits := j.isLt.trans (capacity Q)
  have qfits := (sourceDimension_bounds Q).1.trans_lt (capacity Q)
  simp only [targets,eval',Fin.val_zero,hbool,input,BitVec.ult,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt jfits,Nat.mod_eq_of_lt qfits]

def body (inverse : Bool) := controlledCode false (0:Fin 1)
  (if inverse then -(Real.arcsin (angleAmplitude Q)) else Real.arcsin (angleAmplitude Q))

def applyLoad (inverse : Bool) (v : State (rank Q × (Word 1 × Bool))) :=
  let step := FiniteAbelianWordAction.action (program Q) (targets Q) (input Q) (J:=Bool)
  step (executeWithIndex (body Q inverse) (step v))

private theorem clean (inverse : Bool) (v : State (rank Q × Bool)) :
    applyLoad Q inverse (zeroAngle v) = zeroAngle (controlled false
      (fun j => if j.val<Q then (if inverse then -(Real.arcsin (angleAmplitude Q)) else Real.arcsin (angleAmplitude Q)) else 0) v) := by
  funext x
  rcases x with ⟨j,y,b⟩
  simp only [applyLoad,FiniteAbelianWordAction.action_correct _ _ _ (inj Q),
    FiniteAbelianWordAction.xorBasis,executeWithIndex,body,controlledCode_executes,controlled,zeroAngle,wordXor_cancel]
  by_cases hy : y=0
  · subst y
    have h := marker_bit Q j
    unfold marker at h
    simp only [wordXor_zero_left,ite_true,Fin.val_zero,h,decide_eq_true_eq]
  · cases b <;> simp [hy,rotate,rotateY]

private theorem trig :
    Real.sin (Real.arcsin (angleAmplitude Q))=angleAmplitude Q ∧
    Real.cos (Real.arcsin (angleAmplitude Q))=AmplitudeLoading.remaining (angleAmplitude Q : ℂ) := by
  have qpos : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  have rpos : (0:ℝ)<sourceDimension Q := by exact_mod_cast sourceDimension_pos Q
  have h : (sourceDimension Q : ℝ)<2*(Q:ℝ) := by exact_mod_cast (sourceDimension_bounds Q).2
  have ha : 0≤angleAmplitude Q := by unfold angleAmplitude; positivity
  have h2 : (angleAmplitude Q)^2≤1 := by
    rw [angleAmplitude,div_pow,mul_pow,Real.sq_sqrt rpos.le,Real.sq_sqrt qpos.le]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  exact ⟨Real.sin_arcsin (by linarith) (by nlinarith), by
    rw [Real.cos_arcsin]; simp [AmplitudeLoading.remaining,Complex.normSq_ofReal,pow_two]⟩

def load (inverse : Bool) (v : State (rank Q × Bool)) : State (rank Q × Bool) :=
  fun x => applyLoad Q inverse (zeroAngle v) (x.1,0,x.2)

theorem load_correct (inverse : Bool) (v : State (rank Q × Bool)) :
    load Q inverse v = controlledLoad (fun j => if inverse then -coefficient Q j else coefficient Q j) v := by
  obtain ⟨s,c⟩ := trig Q
  funext x
  rcases x with ⟨j,b⟩
  by_cases hj : j.val<Q <;> cases inverse <;> cases b <;>
    simp [load,clean,zeroAngle,controlled,controlledLoad,coefficient,hj,rotate,rotateY,s,c,AmplitudeLoading.remaining,
      Complex.normSq_neg,Real.cos_neg,Real.sin_neg,sub_eq_add_neg,add_comm]

def compareCost := (WordArithmeticNative.native (program Q) (targets Q)).eventCost.card
def loadCost (inverse : Bool) := 2*compareCost Q + (body Q inverse).length
def loadBits := WordArithmeticQuantum.physicalBits (program Q) 1 + 1

omit [NeZero Q] in
theorem costs (inverse : Bool) : loadCost Q inverse ≤
    2*(12*(w Q+1+86*(w Q+1)^2)+2)+8 ∧ loadBits Q ≤ w Q+3*(w Q+1+86*(w Q+1)^2)+2 := by
  have h := WordArithmeticNative.native_event_bound (program Q) (targets Q)
  have hs : (program Q).steps=2 := rfl
  have hg := compiled_size (program Q)
  have hc := (program Q).cost_bound
  rw [hs] at h hc
  constructor
  · unfold loadCost compareCost body
    rw [controlledCode_length]
    nlinarith
  · unfold loadBits WordArithmeticQuantum.physicalBits
    nlinarith

end
end PESS.FiniteAbelianUniformGates
