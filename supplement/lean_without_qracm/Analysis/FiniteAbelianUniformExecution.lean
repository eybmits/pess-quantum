import Analysis.FiniteAbelianUniformGates
import PESS.NativeNumericSource

/-! Native interval preparation in both directions. Each call includes
three binary Hadamard words, three threshold-controlled public rotations,
and native zero and flag reflections. -/
namespace PESS.FiniteAbelianUniformExecution
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit FiniteAbelianUniform
noncomputable section
set_option maxHeartbeats 1500000
variable (Q : ℕ) [NeZero Q]

def seed (inverse : Bool) (v : State (Register Q)) : State (Register Q) :=
  if inverse then NativeIndexUniform.run Q (FiniteAbelianUniformGates.load Q true v)
  else FiniteAbelianUniformGates.load Q false (NativeIndexUniform.run Q v)

theorem seed_apply (v : State (Register Q)) : seed Q false v=prepare Q v := by
  simp only [seed,Bool.false_eq_true,ite_false,FiniteAbelianUniformGates.load_correct,NativeIndexUniform.run_correct]
  rfl

theorem seed_inverse (v : State (Register Q)) : seed Q true v=(prepare Q).inverse v := by
  simp only [seed,ite_true,FiniteAbelianUniformGates.load_correct,NativeIndexUniform.run_inverse]
  rfl

def run (inverse : Bool) (v : State (Register Q)) :=
  if inverse then seed Q true (NativeNumericSource.nativeFlag (q:=Q)
    (seed Q false (NativeNumericSource.nativeZero (q:=Q) (seed Q true v))))
  else seed Q false (NativeNumericSource.nativeZero (q:=Q)
    (seed Q true (NativeNumericSource.nativeFlag (q:=Q) (seed Q false v))))

omit [NeZero Q] in
private theorem zero_eq (v : State (Register Q)) :
    zeroPhase (init Q) v = phaseFlip (fun x => decide (x≠init Q)) v := by
  funext x
  by_cases h : x=init Q <;> simp [zeroPhase,phaseFlip,h]

theorem run_apply (v : State (Register Q)) : run Q false v=initialization Q v := by
  simp only [run,Bool.false_eq_true,ite_false,seed_apply,seed_inverse,NativeNumericSource.nativeFlag_correct,
    NativeNumericSource.nativeZero_correct]
  rw [show (0,false)=init Q from rfl,zero_eq]
  rfl

theorem run_inverse (v : State (Register Q)) : run Q true v=(initialization Q).inverse v := by
  simp only [run,ite_true,seed_apply,seed_inverse,NativeNumericSource.nativeFlag_correct,
    NativeNumericSource.nativeZero_correct]
  rw [show (0,false)=init Q from rfl,zero_eq]
  rfl

def seedCost (inverse : Bool) := (NativeHadamard.circuit (indexBits Q)).eventCost.card+
  FiniteAbelianUniformGates.loadCost Q inverse

def cost (inverse : Bool) := 2*seedCost Q inverse+seedCost Q (!inverse)+
  (NativeZeroReflection.circuit (indexBits Q)).eventCost.card+(NativeZeroReflection.flagCircuit (indexBits Q)).eventCost.card

def seedBits := FiniteAbelianUniformGates.loadBits Q+(indexBits Q+1)
def bits := seedBits Q+NativeZeroReflection.physicalBits (indexBits Q)

def gateBound (r : ℕ) := 3*(r+2*(12*((r+1)+1+86*((r+1)+1)^2)+2)+8) +120*(r+1)+30
def bitBound (r : ℕ) := (r+1)+3*((r+1)+1+86*((r+1)+1)^2)+2+(r+1)+16*(r+1)+4

omit [NeZero Q] in
theorem costs (inverse : Bool) : cost Q inverse≤gateBound (indexBits Q) ∧ bits Q≤bitBound (indexBits Q) := by
  have ha := FiniteAbelianUniformGates.costs Q inverse
  have hb := FiniteAbelianUniformGates.costs Q (!inverse)
  have hc := NativeZeroReflection.circuit_event_bound (indexBits Q)
  have hm := NativeZeroReflection.physicalBits_bound (indexBits Q)
  simp only [FiniteAbelianUniformGates.w] at ha hb
  simp only [cost,bits,seedBits,seedCost,NativeHadamard.circuit_events,NativeZeroReflection.flagCircuit_events,gateBound,bitBound]
  omega

end
end PESS.FiniteAbelianUniformExecution
