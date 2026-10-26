module

public import PESS.TableWordQuantumCompute
public import PESS.NativeFlagTagPhase

@[expose] public section

/-!
# Actual hybrid predicate phase, with clean compute and uncompute

The arithmetic and fixed-table instruction sequence is executed twice,
around either one native Pauli-Z or the fixed native zero-tag phase. The
result is the exact phase oracle of the independent word-program evaluator
on every encoded input superposition. No predicate-realization hypothesis
or predicate-efficiency hypothesis is introduced.
-/

namespace PESS.TableWordPhase

open QuantumAmplification QuantumCleanCircuit QuantumAngleCircuit
open TableWordProgram TableWordQuantum NativePhaseGate

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {w n m : ℕ} [NeZero w] {J : Type*} [Fintype J]

def outputs (selected : Fin m × Fin w) : Fin 1 → Fin m × Fin w := fun _ => selected

theorem resultWord_bit (p : Program w n m) (selected : Fin m × Fin w)
    (values : Fin n → BitVec w) :
    (resultWord p (outputs selected) values).val.testBit 0 =
      (p.eval values selected.1).getLsbD selected.2.val := by
  exact fromBits_read 1
    (fun k => (p.eval values ((outputs selected) k).1).getLsbD ((outputs selected) k).2.val)
    (0 : Fin 1)

/-- Tensor the actual one-qubit Z matrix with every other register. -/
noncomputable def flagRun (v : State (Frame w m 1 J)) : State (Frame w m 1 J) :=
  fun x => binaryApply (zCircuit (0 : Fin 1)) (fun b => v (x.1, (b, x.2.2))) x.2.1

theorem flagRun_correct (v : State (Frame w m 1 J)) :
    flagRun v = phaseFlip (fun x => x.2.1.val.testBit 0) v := by
  funext x
  rcases x with ⟨regs, flag, tag⟩
  simp only [flagRun, zCircuit_apply, zState, BooleanCompiler.read, Fin.val_zero, phaseFlip]
  rfl

/-- Tensor the literal three-bit flag/tag phase with the remaining registers. -/
noncomputable def taggedRun (v : State (Frame w m 1 (Fin 4 × J))) :
    State (Frame w m 1 (Fin 4 × J)) := fun x =>
  NativeFlagTagPhase.run (fun bt => v (x.1, (bt.1, (bt.2, x.2.2.2)))) (x.2.1, x.2.2.1)

theorem taggedRun_correct (v : State (Frame w m 1 (Fin 4 × J))) :
    taggedRun v = phaseFlip (fun x => x.2.1.val.testBit 0 && decide (x.2.2.1 = 0)) v := by
  funext x
  rcases x with ⟨regs, flag, tag, rest⟩
  simp only [taggedRun, NativeFlagTagPhase.run_correct, NativeFlagTagPhase.mark, phaseFlip]
  rfl

theorem compute_symmetry (p : Program w n m) (selected : Fin m × Fin w) :
    (computeEquiv (J := J) p (outputs selected)).symm = computeEquiv p (outputs selected) := by
  apply Equiv.ext
  intro x
  rfl

private theorem kickback_core {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w)
    (action : State (Frame w m 1 J) → State (Frame w m 1 J))
    (detect : Frame w m 1 J → Bool)
    (haction : ∀v, action v = phaseFlip detect v)
    (e : A → Frame w m 1 J) (he : Function.Injective e) (mark : A → Bool)
    (hmark : ∀x, detect (computeEquiv p (outputs selected) (e x)) = mark x)
    (v : State A) :
    compute p (outputs selected) (action (compute p (outputs selected) (embedState e v))) =
      embedState e (phaseFlip mark v) := by
  classical
  let E := computeEquiv (J := J) p (outputs selected)
  have hinv : E.symm = E := compute_symmetry p selected
  have htwice (y : Frame w m 1 J) : E (E y) = y := by
    simpa only [hinv] using E.symm_apply_apply y
  simp only [compute_correct, haction]
  funext y
  change (if detect (E.symm y) then -(embedState e v) (E.symm (E.symm y))
    else (embedState e v) (E.symm (E.symm y))) = _
  rw [hinv, htwice]
  by_cases hy : ∃x, e x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [hmark, embedState_apply _ he, embedState_apply _ he]
    rfl
  · have hout : ∀x, e x ≠ y := by simpa using hy
    rw [embedState_outside e v y hout, embedState_outside e (phaseFlip mark v) y hout]
    split <;> simp

/-- The whole actual hybrid compute/phase/uncompute action. -/
noncomputable def phase (p : Program w n m) (selected : Fin m × Fin w)
    (v : State (Frame w m 1 J)) : State (Frame w m 1 J) :=
  compute p (outputs selected) (flagRun (compute p (outputs selected) v))

noncomputable def taggedPhase (p : Program w n m) (selected : Fin m × Fin w)
    (v : State (Frame w m 1 (Fin 4 × J))) : State (Frame w m 1 (Fin 4 × J)) :=
  compute p (outputs selected) (taggedRun (compute p (outputs selected) v))

def source {A : Type*} (p : Program w n m) (e : A → Frame w n 1 J) : A → Frame w m 1 J :=
  fun x => TableWordQuantum.embed p (e x)

theorem source_injective {A : Type*} (p : Program w n m) (e : A → Frame w n 1 J)
    (he : Function.Injective e) : Function.Injective (source p e) :=
  (TableWordQuantum.embed_injective p).comp he

def marker {A : Type*} (p : Program w n m) (selected : Fin m × Fin w)
    (e : A → Frame w n 1 J) (x : A) : Bool :=
  (p.eval (e x).1 selected.1).getLsbD selected.2.val

theorem phase_executes {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : A → Frame w n 1 J) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0) (v : State A) :
    phase p selected (embedState (source p e) v) =
      embedState (source p e) (phaseFlip (marker p selected e) v) := by
  apply kickback_core p selected flagRun _ flagRun_correct (source p e)
    (source_injective p e he) (marker p selected e) ?_ v
  intro x
  unfold source
  rw [compute_basis]
  simp only [TableWordQuantum.embed, resultBasis, hzero,
    QuantumAngleWorkspace.wordXor_zero_left]
  exact resultWord_bit p selected (e x).1

theorem taggedPhase_executes {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : A → Frame w n 1 (Fin 4 × J)) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0) (v : State A) :
    taggedPhase p selected (embedState (source p e) v) =
      embedState (source p e)
        (phaseFlip (fun x => marker p selected e x && decide ((e x).2.2.1 = 0)) v) := by
  apply kickback_core p selected taggedRun _ taggedRun_correct (source p e)
    (source_injective p e he) _ ?_ v
  intro x
  unfold source
  rw [compute_basis]
  simp only [TableWordQuantum.embed, resultBasis, hzero,
    QuantumAngleWorkspace.wordXor_zero_left, resultWord_bit]
  rfl

/-- Logical coordinates of the actual hybrid phase, useful when composing
it with a separately certified source reflection. -/
noncomputable def logicalPhase {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w) (e : A → Frame w n 1 J)
    (v : State A) : State A := fun x => phase p selected (embedState (source p e) v) (source p e x)

theorem logicalPhase_correct {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : A → Frame w n 1 J) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0) (v : State A) :
    logicalPhase p selected e v = phaseFlip (marker p selected e) v := by
  funext x
  rw [logicalPhase, phase_executes p selected e he hzero]
  exact embedState_apply _ (source_injective p e he) _ x

noncomputable def logicalTaggedPhase {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w) (e : A → Frame w n 1 (Fin 4 × J))
    (v : State A) : State A := fun x => taggedPhase p selected (embedState (source p e) v) (source p e x)

theorem logicalTaggedPhase_correct {A : Type*} [Fintype A]
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : A → Frame w n 1 (Fin 4 × J)) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0) (v : State A) :
    logicalTaggedPhase p selected e v =
      phaseFlip (fun x => marker p selected e x && decide ((e x).2.2.1 = 0)) v := by
  funext x
  rw [logicalTaggedPhase, taggedPhase_executes p selected e he hzero]
  exact embedState_apply _ (source_injective p e he) _ x

end PESS.TableWordPhase
