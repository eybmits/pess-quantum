module

public import Mathlib.Data.List.OfFn
public import PESS.QuantumShiftCircuit
public import QuantumAlg.Components.BinaryLabelEncoding
public import QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Stages
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Registers
import all QuantumAlg.Components.Encoded.Circuit
import all QuantumAlg.Util.Nat.FixedWidth.Pivot.Word
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Resources

public section

/-!
# Literal native gates for the controlled shifts in phase estimation

Each selected time bit controls an actual modular-offset circuit on two
binary words. The data word uses the canonical prefix below q; the unused
labels are fixed. The two work bits in the large-width construction are
borrowed from the time word and returned by the circuit. The actual matrix
agrees with the controlled cyclic translation used in the sampler proof.
-/

namespace PESS.QuantumNativeShift

open scoped BigOperators
open QuantumAlg QuantumPreparation QuantumAmplification QuantumShiftCircuit

namespace Realization

/-- A computational-basis realization determines every relevant matrix entry. -/
private theorem matrix_entry {D : Type} [DecidableEq D]
    (E : BinaryLabelEncoding D) (layout : QubitLayout E.width)
    (C : UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum)
    (step : D → D)
    (h : UnitaryCircuit.Realizes E C OracleModel.emptyInterpretation step) (r c : D) :
    (C.matrix OracleModel.emptyInterpretation)
      (layout.basisEquiv.symm (E.encode r)) (layout.basisEquiv.symm (E.encode c)) =
      if r = step c then 1 else 0 := by
  have hk := congrArg
    (fun state : NormalizedVector layout.toQuantum.register => state (layout.basisEquiv.symm (E.encode r)))
    (h.apply_encoded_ket c)
  change (C.matrix OracleModel.emptyInterpretation).applyVec
    (NormalizedVector.ket (R := layout.toQuantum.register) (layout.basisEquiv.symm (E.encode c))).vec
    (layout.basisEquiv.symm (E.encode r)) = _ at hk
  simp only [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket, NormalizedVector.ket_apply] at hk
  simpa only [EmbeddingLike.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, E.encode_injective.eq_iff] using hk

end Realization

open QuantumAlg.MAU.Multiplication.Accumulate.Gidney

variable (q m : ℕ) [NeZero q] (hq : q ≤ 2 ^ m)

def modulus : Fin (2 ^ m + 1) := ⟨q, by omega⟩

/-- The physical basis update subtracts; its amplitude action therefore translates forward. -/
def offset (selected : Fin m) : Fin ((modulus q m hq).val + 1) :=
  ⟨(-((2 ^ selected.val : ℕ) : ZMod q)).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩

def embed (v : ZMod q × ZMod (2 ^ m)) : Fin (2 ^ m) × Fin (2 ^ m) :=
  (⟨v.2.val, v.2.val_lt⟩, ⟨v.1.val, v.1.val_lt.trans_le hq⟩)

theorem embed_injective : Function.Injective (embed q m hq) := by
  intro v w h
  apply Prod.ext
  · apply ZMod.val_injective
    exact congrArg (fun z : Registers m => z.2.val) h
  · apply ZMod.val_injective
    exact congrArg (fun z : Registers m => z.1.val) h

def amount (selected : Fin m) (t : ZMod (2 ^ m)) : ZMod q :=
  if t.val.testBit selected.val then (2 ^ selected.val : ℕ) else 0

def backward (selected : Fin m) (v : ZMod q × ZMod (2 ^ m)) : ZMod q × ZMod (2 ^ m) :=
  (v.1 - amount q m selected v.2, v.2)

def forward (selected : Fin m) (v : ZMod q × ZMod (2 ^ m)) : ZMod q × ZMod (2 ^ m) :=
  (v.1 + amount q m selected v.2, v.2)

theorem backward_forward (selected : Fin m) (v : ZMod q × ZMod (2 ^ m)) :
    backward q m selected (forward q m selected v) = v := by
  simp [backward, forward]

theorem forward_backward (selected : Fin m) (v : ZMod q × ZMod (2 ^ m)) :
    forward q m selected (backward q m selected v) = v := by
  simp [backward, forward]

/-- The native full-word circuit preserves the canonical q-dimensional subspace exactly. -/
private theorem selectedOutput_embed (selected : Fin m) (v : ZMod q × ZMod (2 ^ m)) :
    selectedOutput selected (modulus q m hq) (offset q m hq selected) (embed q m hq v) =
      embed q m hq (backward q m selected v) := by
  apply Prod.ext
  · rfl
  · unfold selectedOutput embed backward amount
    dsimp
    by_cases hb : v.2.val.testBit selected.val = true
    · simp only [hb, ↓reduceIte]
      apply Fin.ext
      rw [QuantumAlg.Nat.FixedWidth.gidneyModularWord_valid _ _ _ v.1.val_lt]
      change (v.1.val + (-((2 ^ selected.val : ℕ) : ZMod q)).val) % q =
        (v.1 - ((2 ^ selected.val : ℕ) : ZMod q)).val
      rw [sub_eq_add_neg, ZMod.val_add]
    · simp [hb]

private noncomputable def circuit (selected : Fin m) :=
  stageProgram m selected (modulus q m hq) (offset q m hq selected)

/-- This is an entry of the actual native circuit matrix, restricted to canonical labels. -/
noncomputable def matrix (selected : Fin m) (r c : ZMod q × ZMod (2 ^ m)) : ℂ :=
  let physical := QubitLayout.canonical (encoding m).width
  (circuit q m hq selected).matrix OracleModel.emptyInterpretation
    (physical.basisEquiv.symm ((encoding m).encode (embed q m hq r)))
    (physical.basisEquiv.symm ((encoding m).encode (embed q m hq c)))

theorem matrix_entry (selected : Fin m) (r c : ZMod q × ZMod (2 ^ m)) :
    matrix q m hq selected r c = if c = forward q m selected r then 1 else 0 := by
  unfold matrix circuit
  rw [Realization.matrix_entry (encoding m) (QubitLayout.canonical _) _ _
    (gidneyStage_realizes m selected (modulus q m hq) (offset q m hq selected))]
  simp only [selectedOutput_embed, (embed_injective q m hq).eq_iff]
  have he : r = backward q m selected c ↔ c = forward q m selected r := by
    constructor
    · intro h
      rw [h, forward_backward]
    · intro h
      rw [h, backward_forward]
  simp only [he]

noncomputable def apply (selected : Fin m) (v : State (ZMod q × ZMod (2 ^ m))) :
    State (ZMod q × ZMod (2 ^ m)) :=
  fun r => ∑ c, matrix q m hq selected r c * v c

/-- Actual native modular-shift matrix action, on arbitrary superpositions. -/
theorem apply_eq_controlledShift (selected : Fin m) (v : State (ZMod q × ZMod (2 ^ m))) :
    apply q m hq selected v = controlledShift (amount q m selected) v := by
  funext r
  simp only [apply, matrix_entry, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Count the events of the actual native circuit, rather than an assigned label. -/
noncomputable def eventCount (selected : Fin m) : ℕ :=
  (circuit q m hq selected).eventCost.card

def eventBound (width : ℕ) : ℕ := stageEventBound width

/-- The emitted event count belongs to the actual gate word used above. -/
theorem event_count (selected : Fin m) :
    eventCount q m hq selected ≤ eventBound m :=
  gidneyStage_event_count_bound m selected (modulus q m hq) (offset q m hq selected)

def interfaceWidth (width : ℕ) : ℕ := (encoding width).width

/-- All native gates use exactly the two binary words; helper bits are borrowed and restored. -/
theorem qubit_count : interfaceWidth m = 2 * m :=
  (gidneyStage_interface m).1


/-- The public unitary uses the actual native matrix as its execution function. -/
noncomputable def nativeUnitary (selected : Fin m) : Unitary (ZMod q × ZMod (2 ^ m)) :=
  QuantumQFT.ofMassPreservingEquiv
    { toFun := apply q m hq selected
      invFun := (controlledShift (amount q m selected)).inverse
      left_inv := by
        intro v
        rw [apply_eq_controlledShift]
        exact Unitary.inverse_apply _ _
      right_inv := by
        intro v
        rw [apply_eq_controlledShift]
        exact Unitary.apply_inverse _ _
      map_add' := by
        intro u v
        simp only [apply_eq_controlledShift]
        exact map_add (controlledShift (amount q m selected)).toLinearEquiv _ _
      map_smul' := by
        intro c v
        simp only [apply_eq_controlledShift, RingHom.id_apply]
        exact map_smul (controlledShift (amount q m selected)).toLinearEquiv _ _ }
    (by
      intro v
      change mass (apply q m hq selected v) = mass v
      rw [apply_eq_controlledShift]
      exact Unitary.mass_preserved _ _)

theorem nativeUnitary_eq (selected : Fin m) :
    nativeUnitary q m hq selected = controlledShift (amount q m selected) := by
  cases hU : nativeUnitary q m hq selected with
  | mk U hu =>
    cases hV : controlledShift (amount q m selected) with
    | mk V hv =>
      have he : U = V := by
        apply LinearEquiv.ext
        intro v
        have h := apply_eq_controlledShift q m hq selected v
        change nativeUnitary q m hq selected v = controlledShift (amount q m selected) v at h
        simpa only [hU, hV] using h
      subst V
      rfl

/-- One literal modular-arithmetic circuit per time bit. -/
noncomputable def nativeShifts : List (Unitary (ZMod q × ZMod (2 ^ m))) :=
  List.ofFn (nativeUnitary q m hq)

theorem nativeShifts_refines : nativeShifts q m hq = shiftCircuit q m := by
  unfold nativeShifts
  have hu : nativeUnitary q m hq = fun i => controlledShift (amount q m i) :=
    funext (nativeUnitary_eq q m hq)
  rw [hu]
  change (List.ofFn (fun i : Fin m => controlledShift (fun t : ZMod (2 ^ m) =>
    if t.val.testBit i.val then ((2 ^ i.val : ℕ) : ZMod q) else 0))) = _
  simpa [shiftCircuit] using
    List.ofFn_getElem_eq_map (List.range m)
      (fun i => controlledShift (fun t : ZMod (2 ^ m) =>
        if t.val.testBit i then ((2 ^ i : ℕ) : ZMod q) else 0))

/-- The physically implemented time word has only Hadamards, modular-add gates, and native QFT gates. -/
noncomputable def nativePhaseCircuit : List (Unitary (ZMod q × ZMod (2 ^ m))) :=
  [QuantumHadamard.liftRight (timeUniform m)] ++ nativeShifts q m hq ++
    [QuantumHadamard.liftRight (nativeTimeFourier m)]

theorem nativePhaseCircuit_refines : nativePhaseCircuit q m hq = phaseCircuit q m := by
  simp only [nativePhaseCircuit, nativeShifts_refines, phaseCircuit]

/-- The primitive analyzed in the sampler is the actual native execution on its invariant subspace. -/
theorem nativePhaseCircuit_executes (v : State (ZMod q)) (x : ZMod q) (y : ZMod (2 ^ m)) :
    QuantumHadamard.runCircuit (nativePhaseCircuit q m hq) (initialTime m v) (x, y) =
      QuantumFourierMeasurement.phaseOutput v y x := by
  rw [nativePhaseCircuit_refines]
  exact phaseCircuit_executes m v x y

/-- Sum counters of the emitted modular words in the same bit order as execution. -/
noncomputable def shiftEventCount : ℕ := (List.ofFn (eventCount q m hq)).sum

theorem shift_event_count : shiftEventCount q m hq ≤ m * eventBound m := by
  unfold shiftEventCount
  rw [List.sum_ofFn]
  calc
    ∑ i : Fin m, eventCount q m hq i ≤ ∑ _i : Fin m, eventBound m :=
      Finset.sum_le_sum (fun i _ => event_count q m hq i)
    _ = m * eventBound m := by simp

/-- A coarse polynomial bound on the actual standard-gate modular-addition word. -/
theorem eventBound_polynomial (width : ℕ) : eventBound width ≤ 6000 * (width + 1) ^ 2 := by
  unfold eventBound stageEventBound
  split_ifs with hs
  · nlinarith
  · rw [QuantumAlg.MAU.Addition.Gidney.gidneyModularOffsetEventBound_expanded]
    have h₀ : Nat.clog 2 width ≤ width :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    have h₁ : Nat.clog 2 (1 + width) ≤ 1 + width :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    calc
      _ ≤ 4 * (6 * ((1 + width) * (39 * (1 + width) + 1)) +
          30 * (width * (39 * width + 1)) + 24 * width + 18) := by gcongr
      _ ≤ 6000 * (width + 1) ^ 2 := by nlinarith

/-- All controlled shift gates in a phase-estimation attempt have a polynomial total. -/
theorem shift_event_count_polynomial :
    shiftEventCount q m hq ≤ 6000 * m * (m + 1) ^ 2 := by
  calc
    _ ≤ m * eventBound m := shift_event_count q m hq
    _ ≤ m * (6000 * (m + 1) ^ 2) := Nat.mul_le_mul_left m (eventBound_polynomial m)
    _ = _ := by ring

end PESS.QuantumNativeShift
