import Analysis.QRACMPhysicalProgram
import Analysis.QRACMPhysicalAmplification

/-! Composition rule for executable amplification on two layouts of
the same register. The rank unitary is undone after every inverse. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
noncomputable section
set_option maxHeartbeats 800000

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem embed_equiv (e : X ≃ Y) (v : State X) : embedState e v = v ∘ e.symm := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [embedState_apply _ e.injective, Function.comp_apply, Equiv.symm_apply_apply]

variable [DecidableEq X] {w : ℕ}

theorem run_on_joint (p : ProgramLayout X w) (e : X ≃ Y)
    (P : Unitary X) (U : Unitary Y) (source : State Y)
    (flag : Y → Bool) (agree : ∀ x, flag (e x) = p.sign x)
    (init : P (ket p.first) ∘ e.symm = source)
    (f b : State X → State X)
    (hf : ∀ v, f v = U (P v ∘ e.symm) ∘ e)
    (hb : ∀ v, b v = P.inverse (U.inverse (v ∘ e.symm) ∘ e))
    (j : ℕ) :
    p.runList f b (amplificationCode j) (ket p.first) ∘ e.symm = run (U source) flag j := by
  let V := P.comp (reindex e.symm U)
  rw [p.runList_eq f b V hf hb,←embed_equiv,←amplify_embed e e.injective _ _ flag agree,embed_equiv]
  have E : V (ket p.first) ∘ e.symm = U source := by
    funext y
    change U (P (ket p.first) ∘ e.symm) (e (e.symm y)) = U source y
    rw [init,Equiv.apply_symm_apply]
  rw [E]

end
end PESS.QRACMPhysicalBudget
