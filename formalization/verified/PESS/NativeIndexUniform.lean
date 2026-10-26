module

public import PESS.NativeHadamard
public import PESS.QuantumSourceCircuit

@[expose] public section

/-! The native addressed Hadamard word on the numerical source index. -/

namespace PESS.NativeIndexUniform

open QuantumAmplification QuantumHadamard QuantumSourceCircuit QuantumPaddedExecution

variable {J : Type*} [Fintype J]

def indexEquiv (q : ℕ) : Fin (sourceDimension q) ≃ Fin (2 ^ indexBits q) :=
  finCongr (indexBits_dimension q).symm

noncomputable def run (q : ℕ) (v : State (Fin (sourceDimension q) × J)) :
    State (Fin (sourceDimension q) × J) :=
  fun x => NativeHadamard.withSpectator (indexBits q)
    (fun y => v ((indexEquiv q).symm y.1, y.2)) (indexEquiv q x.1, x.2)

theorem run_correct (q : ℕ) (v : State (Fin (sourceDimension q) × J)) :
    run q v = liftLeft (indexUniform q) v := by
  funext x
  rw [run, NativeHadamard.withSpectator_correct]
  rfl

theorem run_inverse (q : ℕ) (v : State (Fin (sourceDimension q) × J)) :
    run q v = (liftLeft (indexUniform q)).inverse v := by
  funext x
  rw [run, NativeHadamard.withSpectator_inverse]
  rfl

theorem events (q : ℕ) : (NativeHadamard.circuit (indexBits q)).eventCost.card = indexBits q :=
  NativeHadamard.circuit_events _

end PESS.NativeIndexUniform
