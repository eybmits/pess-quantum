import PESS.WordArithmeticQuantum

/-! A compiled word permutation restricted to a binary encoding of a
finite input type. Both its physical matrix and its clean scratch are explicit. -/
namespace PESS.FiniteAbelianWordAction
open WordArithmeticProgram QuantumCleanCircuit QuantumAngleWorkspace QuantumAmplification
noncomputable section
variable {X J : Type*} [Fintype X] [Fintype J] {w n m b : ℕ} [NeZero w]
variable (prog : Program w n m) (bits : Fin b → Fin m × Fin w) (encode : X → Fin n → BitVec w)

def pack (x : X × (QuantumAngleCircuit.Word b × J)) :=
  WordArithmeticQuantum.embed prog bits (encode x.1,x.2)

omit [Fintype X] [Fintype J] in
theorem injective (h : Function.Injective encode) : Function.Injective (pack (J:=J) prog bits encode) := by
  intro x y he
  have hh := WordArithmeticQuantum.embed_injective _ _ he
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  exact Prod.ext (h h₁) h₂

def outWord (x : X) := WordArithmeticQuantum.outputWord prog bits (encode x)

def xorBasis (f : X → QuantumAngleCircuit.Word b) (x : X × (QuantumAngleCircuit.Word b × J)) :=
  (x.1,wordXor x.2.1 (f x.1),x.2.2)

def equiv (f : X → QuantumAngleCircuit.Word b) : (X × (QuantumAngleCircuit.Word b × J)) ≃ (X × (QuantumAngleCircuit.Word b × J)) where
  toFun := xorBasis f
  invFun := xorBasis f
  left_inv := by rintro ⟨x,y,j⟩; simp [xorBasis,wordXor_cancel]
  right_inv := by rintro ⟨x,y,j⟩; simp [xorBasis,wordXor_cancel]

theorem matrix (v : State (X × (QuantumAngleCircuit.Word b × J))) :
    WordArithmeticQuantum.NativeMatrix.withSpectator (WordArithmeticQuantum.code prog bits)
      (embedState (pack prog bits encode) v) =
    embedState (pack prog bits encode) (fun x => v (xorBasis (outWord prog bits encode) x)) := by
  rw [WordArithmeticQuantum.NativeMatrix.withSpectator_eq]
  apply refinement _ (equiv (outWord prog bits encode)) (pack prog bits encode) _ v
  intro x
  unfold pack
  rw [WordArithmeticQuantum.basis_action]
  rfl

def action (v : State (X × (QuantumAngleCircuit.Word b × J))) : State (X × (QuantumAngleCircuit.Word b × J)) :=
  fun x => WordArithmeticQuantum.NativeMatrix.withSpectator (WordArithmeticQuantum.code prog bits)
    (embedState (pack prog bits encode) v) (pack prog bits encode x)

theorem action_correct (h : Function.Injective encode) (v : State (X × (QuantumAngleCircuit.Word b × J))) :
    action prog bits encode v = fun x => v (xorBasis (outWord prog bits encode) x) := by
  funext x
  unfold action
  rw [matrix,embedState_apply _ (injective prog bits encode h)]

end
end PESS.FiniteAbelianWordAction
