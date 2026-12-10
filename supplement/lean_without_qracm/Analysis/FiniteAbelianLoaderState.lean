import Analysis.FiniteAbelianNativeAngles
import PESS.NativeLoaderInverse

/-! The native arithmetic gate matrices realize all three rotations and their
inverse on arbitrary superpositions, with clean amplitude and work registers. -/
namespace PESS.FiniteAbelianLoaderState
open QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumAngleWorkspace QuantumAngleEncoding
open FiniteAbelianNativeAngles FiniteAbelianCoefficients QuantumAlg
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k m R : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

abbrev gates (p B R : ℕ) (beta : Bool) := (lowered q d a p B R beta).code
abbrev targets (p B R : ℕ) (beta : Bool) :=
  RawWordNative.outputBits (builder q d a p B beta).code (outputs q d a p B R beta)
abbrev values (p B : ℕ) (j : Fin R) := fun i =>
  SignedWord.encode (loaderWidth q d a p B R) (RawLoaderProgram.initial j i)

private theorem fits (p B : ℕ) (j : Fin R) : j.val<2^(loaderWidth q d a p B R) :=
  j.isLt.trans ((Nat.lt_log2_self : R<2^(R.log2+1)).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold loaderWidth FiniteAbelianLoaderWidth.width; omega)))

theorem output (p B : ℕ) (beta : Bool) (j : Fin R) :
    WordArithmeticQuantum.outputWord (gates q d a p B R beta) (targets q d a p B R beta)
      (values q d a p B j) = word q d a p B beta j.val := by
  apply BooleanCompiler.state_ext
  intro t
  rw [WordArithmeticQuantum.outputWord, fromBits_read]
  dsimp only [gates,targets,values,RawWordNative.outputBits,outputs,Fin.val_castLE]
  rw [RawWordNative.source_output _ _ (builder_safe q d a p B beta j),builder_correct q d a p B beta j]
  have ht := t.isLt
  have hw : t.val < loaderWidth q d a p B R := by unfold loaderWidth; omega
  simp only [SignedWord.encode,BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and,BooleanCompiler.read]

abbrev regs (p : ℕ) := Fin R × (QuantumAngleCircuit.Word (width p) × Bool)

def embed (p B : ℕ) (beta : Bool) (x : regs (R:=R) p) :=
  WordArithmeticQuantum.embed (gates q d a p B R beta) (targets q d a p B R beta)
    (values q d a p B x.1,x.2)

private theorem injective (p B : ℕ) (beta : Bool) : Function.Injective (embed (R:=R) q d a p B beta) := by
  intro x y he
  have h := (WordArithmeticQuantum.embed_injective _ _ he)
  have hc := congrArg (fun z => (z.1 (0:Fin 1)).toNat) h
  have hi : x.1.val = y.1.val := by
    simpa [values,RawLoaderProgram.initial,SignedWord.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits q d a p B _)] using hc
  have hh := congrArg Prod.snd h
  exact Prod.ext (Fin.ext hi) hh

def code (p B R : ℕ) (beta : Bool) :=
  WordArithmeticQuantum.code (gates q d a p B R beta) (targets q d a p B R beta)

theorem executes (p B : ℕ) (beta : Bool) (v : State (regs (R:=R) p)) :
    WordArithmeticQuantum.NativeMatrix.withSpectator (code q d a p B R beta) (embedState (embed q d a p B beta) v) =
    embedState (embed q d a p B beta) (computeState (fun j : Fin R => word q d a p B beta j.val) v) := by
  rw [WordArithmeticQuantum.NativeMatrix.withSpectator_eq]
  apply refinement _ (computeEquiv (fun j : Fin R => word q d a p B beta j.val)) (embed q d a p B beta) _ v
  intro x
  unfold embed code
  rw [WordArithmeticQuantum.basis_action]
  simp only [WordArithmeticQuantum.basis,output]
  rfl

def action (p B : ℕ) (beta : Bool) (v : State (regs (R:=R) p)) : State (regs (R:=R) p) :=
  fun x => WordArithmeticQuantum.NativeMatrix.withSpectator (code q d a p B R beta)
    (embedState (embed q d a p B beta) v) (embed q d a p B beta x)

theorem action_correct (p B : ℕ) (beta : Bool) (v : State (regs (R:=R) p)) :
    action q d a p B beta v = computeState (fun j : Fin R => word q d a p B beta j.val) v := by
  funext x
  unfold action
  rw [executes,embedState_apply _ (injective q d a p B beta)]

def rotation (p B : ℕ) (axis inverse : Bool) (v : State (regs (R:=R) p)) :=
  let ops := angleCode p axis
  action q d a p B axis (executeWithIndex (if inverse then AngleCircuitInverse.inverseCode ops else ops)
    (action q d a p B axis v))

def loader (p B : ℕ) (inverse : Bool) (v : State (regs (R:=R) p)) :=
  rotation q d a p B false inverse (rotation q d a p B true inverse (rotation q d a p B false inverse v))

theorem loader_zero (p B : ℕ) (v : State (Fin R × Bool)) :
    loader q d a p B false (zeroAngle v) =
    zeroAngle (QuantumNumericLoader.unitary p (fun j : Fin R => (FiniteAbelianLoaderProgram.entryValue q d a p B j.val).value) v) := by
  simp only [loader,rotation,action_correct,Bool.false_eq_true,ite_false]
  let e (j : Fin R) := (FiniteAbelianLoaderProgram.entryValue q d a p B j.val).value
  have h := QuantumAngleWorkspace.runLoader_zero p e (fun j => norm_bound q d a p B j.val) v
  simpa only [QuantumAngleWorkspace.runLoader,QuantumAngleWorkspace.runAngle,word,e] using h

theorem loader_inverse (p B : ℕ) (v : State (Fin R × Bool)) :
    loader q d a p B true (zeroAngle v) = zeroAngle ((QuantumNumericLoader.unitary p
      (fun j : Fin R => (FiniteAbelianLoaderProgram.entryValue q d a p B j.val).value)).inverse v) := by
  have cancel (axis : Bool) (u : State (regs (R:=R) p)) :
      rotation q d a p B axis true (rotation q d a p B axis false u)=u := by
    simp [rotation,action_correct,computeState_inverse,AngleCircuitInverse.executeWithIndex_inverse]
  have eq (u : State (regs (R:=R) p)) : loader q d a p B true (loader q d a p B false u)=u := by
    simp only [loader,cancel]
  have h := eq (zeroAngle ((QuantumNumericLoader.unitary p
    (fun j : Fin R => (FiniteAbelianLoaderProgram.entryValue q d a p B j.val).value)).inverse v))
  rw [loader_zero,Unitary.apply_inverse] at h
  exact h

end
end PESS.FiniteAbelianLoaderState
