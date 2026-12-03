module

public import PESS.QuantumNativeQFT
public import QuantumAlg.Components.QubitPrimitive
public import QuantumAlg.Core.Base.Layout.Qubit
public import QuantumAlg.Core.Base.WireAddress
import all QuantumAlg.Components.QubitPrimitive
import all QuantumAlg.Components.QubitPrimitive.Operator
import all QuantumAlg.Core.Base.UnitaryCircuit

@[expose] public section

/-!
# A literal native compiler for Boolean straight-line programs

Each source instruction reads only earlier wires and writes one fresh
ancilla. The generated list contains only actual X, CNOT, and Toffoli
instructions. Its native execution agrees with ordinary assignment
semantics on zero work bits, and its actual event count is at most twice
the number of source instructions.
-/

namespace PESS.BooleanCompiler

open QuantumAlg

abbrev State (w : ℕ) := Fin (2 ^ w)
abbrev Gate (w : ℕ) := QubitPrimitive w

def wire {w : ℕ} (i : Fin w) : Fin w := WireAddress.littleEndianWire i
def read {w : ℕ} (i : Fin w) (x : State w) : Bool := x.val.testBit i.val
def flip {w : ℕ} (i : Fin w) (x : State w) : State w := WireAddress.flipBit (wire i) x

theorem read_eq_testBit {w : ℕ} (i : Fin w) (x : State w) : read i x = x.val.testBit i.val := rfl

theorem wire_injective {w : ℕ} : Function.Injective (wire (w := w)) := by
  intro i j h
  have he := congrArg WireAddress.bitIndex h
  simpa only [wire, WireAddress.bitIndex_littleEndianWire] using he

theorem wire_ne {w : ℕ} {i j : Fin w} (h : i ≠ j) : wire i ≠ wire j :=
  fun he => h (wire_injective he)

theorem state_ext {w : ℕ} {x y : State w} (h : ∀i : Fin w, read i x = read i y) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact h ⟨i, hi⟩
  · have hw : w ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)),
      Nat.testBit_lt_two_pow (y.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))]

theorem read_flip {w : ℕ} (i j : Fin w) (x : State w) :
    read j (flip i x) = if j = i then !(read j x) else read j x := by
  by_cases h : j = i
  · subst j
    simpa only [read, flip, wire, WireAddress.bitIndex_littleEndianWire, ite_true] using
      WireAddress.bit_flipBit_self (wire i) x
  · rw [ite_eq_right h]
    simpa only [read, flip, wire, WireAddress.bitIndex_littleEndianWire] using
      WireAddress.bit_flipBit_of_ne (wire_ne (Ne.symm h)) x

theorem read_flipBit {w : ℕ} (i j : Fin w) (x : State w) :
    read j (WireAddress.flipBit (wire i) x) = if j = i then !(read j x) else read j x :=
  read_flip i j x

theorem read_cnot {w : ℕ} (c t j : Fin w) (x : State w) :
    read j (WireAddress.cnotMap (wire c) (wire t) x) =
      if j = t then read j x ^^ read c x else read j x := by
  change read j (if x.val.testBit (WireAddress.bitIndex (wire c)).val then flip t x else x) = _
  simp only [wire, WireAddress.bitIndex_littleEndianWire]
  change read j (if read c x then flip t x else x) = _
  cases read c x <;> simp [read_flip]

theorem read_toffoli {w : ℕ} (a b t j : Fin w) (x : State w) :
    read j (WireAddress.toffoliMap (wire a) (wire b) (wire t) x) =
      if j = t then read j x ^^ (read a x && read b x) else read j x := by
  change read j (if x.val.testBit (WireAddress.bitIndex (wire a)).val &&
      x.val.testBit (WireAddress.bitIndex (wire b)).val then flip t x else x) = _
  simp only [wire, WireAddress.bitIndex_littleEndianWire]
  change read j (if read a x && read b x then flip t x else x) = _
  cases read a x <;> cases read b x <;> simp [read_flip]

def stepList {w : ℕ} : List (Gate w) → State w → State w
  | [], x => x
  | gate :: rest, x => stepList rest (gate.applyLabel x)

theorem stepList_append {w : ℕ} (first second : List (Gate w)) (x : State w) :
    stepList (first ++ second) x = stepList second (stepList first x) := by
  induction first generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem stepList_reverse {w : ℕ} (gates : List (Gate w)) (x : State w) :
    stepList gates.reverse (stepList gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [List.reverse_cons, stepList_append]
      change g.applyLabel (stepList gs.reverse (stepList gs (g.applyLabel x))) = x
      rw [ih]
      exact QubitPrimitive.applyLabel_applyLabel g x

/-- Ordinary destructive assignment, used only as the independent classical specification. -/
def write {w : ℕ} (t : Fin w) (v : Bool) (x : State w) : State w :=
  if read t x = v then x else flip t x

theorem read_write {w : ℕ} (t j : Fin w) (v : Bool) (x : State w) :
    read j (write t v x) = if j = t then v else read j x := by
  by_cases h : j = t
  · subst j
    cases hr : read t x <;> cases v <;> simp [write, hr, read_flip]
  · simp only [write]
    split_ifs <;> simp [read_flip, h]

/-- A source instruction may only inspect the existing `n` wires. -/
inductive Op (n : ℕ) where
  | constant (value : Bool)
  | negate (source : Fin n)
  | xor (first second : Fin n)
  | conjunction (first second : Fin n)
  deriving DecidableEq

def old {n w : ℕ} (hn : n < w) (i : Fin n) : Fin w := ⟨i.val, by omega⟩
def fresh {n w : ℕ} (hn : n < w) : Fin w := ⟨n, hn⟩

theorem old_ne_fresh {n w : ℕ} (hn : n < w) (i : Fin n) : old hn i ≠ fresh hn := by
  intro h
  have := congrArg Fin.val h
  simp only [old, fresh] at this
  omega

theorem old_injective {n w : ℕ} (hn : n < w) : Function.Injective (old hn) := by
  intro a b h
  exact Fin.ext (congrArg (fun z : Fin w => z.val) h)

noncomputable def evaluate {n w : ℕ} (op : Op n) (hn : n < w) (x : State w) : Bool :=
  match op with
  | .constant b => b
  | .negate a => !(read (old hn a) x)
  | .xor a b => read (old hn a) x ^^ read (old hn b) x
  | .conjunction a b => read (old hn a) x && read (old hn b) x

/-- The compiler handles coincident AND controls by emitting CNOT. Thus
every actual Toffoli has three genuinely distinct physical wires. -/
noncomputable def emit {n w : ℕ} (op : Op n) (hn : n < w) : List (Gate w) :=
  match op with
  | .constant false => []
  | .constant true => [.x (wire (fresh hn))]
  | .negate a => [.x (wire (fresh hn)), .cnot (wire (old hn a)) (wire (fresh hn)) (wire_ne (old_ne_fresh hn a))]
  | .xor a b => [.cnot (wire (old hn a)) (wire (fresh hn)) (wire_ne (old_ne_fresh hn a)),
      .cnot (wire (old hn b)) (wire (fresh hn)) (wire_ne (old_ne_fresh hn b))]
  | .conjunction a b =>
      if h : a = b then [.cnot (wire (old hn a)) (wire (fresh hn)) (wire_ne (old_ne_fresh hn a))]
      else [.toffoli (wire (old hn a)) (wire (old hn b)) (wire (fresh hn))
        (wire_ne (fun he => h (old_injective hn he)))
        (wire_ne (old_ne_fresh hn a)) (wire_ne (old_ne_fresh hn b))]

theorem emit_length {n w : ℕ} (op : Op n) (hn : n < w) : (emit op hn).length ≤ 2 := by
  cases op with
  | constant b => cases b <;> simp [emit]
  | negate a => simp [emit]
  | xor a b => simp [emit]
  | conjunction a b => by_cases h : a = b <;> simp [emit, h]

theorem emit_read {n w : ℕ} (op : Op n) (hn : n < w) (x : State w) (j : Fin w) :
    read j (stepList (emit op hn) x) =
      if j = fresh hn then read j x ^^ evaluate op hn x else read j x := by
  cases op with
  | constant b => cases b <;> simp [emit, stepList, QubitPrimitive.applyLabel, evaluate, read_flipBit]
  | negate a =>
      simp only [emit, stepList, QubitPrimitive.applyLabel, read_cnot, read_flipBit,
        ite_eq_right (old_ne_fresh hn a), evaluate]
      by_cases hj : j = fresh hn
      · simp only [hj, ite_true]
        cases read (fresh hn) x <;> cases read (old hn a) x <;> rfl
      · simp [hj]
  | xor a b =>
      simp only [emit, stepList, QubitPrimitive.applyLabel, read_cnot,
        ite_eq_right (old_ne_fresh hn b), evaluate]
      by_cases hj : j = fresh hn
      · simp only [hj, ite_true, Bool.xor_assoc]
      · simp [hj]
  | conjunction a b =>
      by_cases hab : a = b
      · subst b
        simp [emit, stepList, QubitPrimitive.applyLabel, read_cnot, evaluate]
      · simp [emit, hab, stepList, QubitPrimitive.applyLabel, read_toffoli, evaluate]

theorem emit_assign {n w : ℕ} (op : Op n) (hn : n < w) (x : State w)
    (hclean : read (fresh hn) x = false) :
    stepList (emit op hn) x = write (fresh hn) (evaluate op hn x) x := by
  apply state_ext
  intro j
  rw [emit_read, read_write]
  by_cases hj : j = fresh hn
  · simp [hj, hclean]
  · simp [hj]

/-- Type-safe straight-line syntax. Every instruction allocates exactly
one new value, and subsequent instructions may refer to it. -/
inductive Program : ℕ → ℕ → Type where
  | nil (n : ℕ) : Program n 0
  | cons {n k : ℕ} (op : Op n) (rest : Program (n + 1) k) : Program n (k + 1)

noncomputable def compile : {n k : ℕ} → Program n k → {w : ℕ} → n + k ≤ w → List (Gate w)
  | _, _, .nil _, _, _ => []
  | n, k + 1, .cons op rest, w, hw => emit op (by omega) ++ compile rest (by omega)

noncomputable def classicalRun : {n k : ℕ} → Program n k → {w : ℕ} → n + k ≤ w → State w → State w
  | _, _, .nil _, _, _, x => x
  | n, k + 1, .cons op rest, w, hw, x =>
      classicalRun rest (by omega) (write (fresh (by omega : n < w)) (evaluate op (by omega) x) x)

def CleanFrom {w : ℕ} (n k : ℕ) (x : State w) : Prop :=
  ∀i : Fin w, n ≤ i.val → i.val < n + k → read i x = false

theorem write_clean_tail {n k w : ℕ} (hw : n + (k + 1) ≤ w) (x : State w)
    (hclean : CleanFrom n (k + 1) x) (v : Bool) :
    CleanFrom (n + 1) k (write (fresh (by omega : n < w)) v x) := by
  intro j hj hjend
  rw [read_write, ite_eq_right (by intro he; have := congrArg Fin.val he; simp only [fresh] at this; omega)]
  exact hclean j (by omega) (by omega)

/-- The actual emitted gates agree with assignment semantics on every clean
work register, including arbitrary input and untouched output bits. -/
theorem compile_correct {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w)
    (x : State w) (hclean : CleanFrom n k x) :
    stepList (compile p hw) x = classicalRun p hw x := by
  induction p generalizing w with
  | nil n => rfl
  | @cons n k op rest ih =>
      have hn : n < w := by omega
      have hz : read (fresh hn) x = false := hclean (fresh hn) (by rfl) (by simp [fresh])
      rw [compile, stepList_append, emit_assign op hn x hz]
      exact ih (by omega) _ (write_clean_tail hw x hclean _)

theorem compile_length {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w) :
    (compile p hw).length ≤ 2 * k := by
  induction p generalizing w with
  | nil n => simp [compile]
  | @cons n k op rest ih =>
      rw [compile, List.length_append]
      have hh := emit_length op (by omega : n < w)
      have ht := ih (by omega : n + 1 + k ≤ w)
      omega

/-- Actual native circuit for a literal finite instruction list. -/
noncomputable def nativeProgram {w : ℕ} : List (Gate w) →
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical w).toQuantum
  | [] => UnitaryCircuit.identity AlgorithmGate.model .empty _
  | g :: gs => (g.circuit (QubitLayout.canonical w) .empty).seq (nativeProgram gs)

theorem nativeProgram_events {w : ℕ} (gates : List (Gate w)) :
    (nativeProgram gates).eventCost.card = gates.length := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
      rw [nativeProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add,
        QubitPrimitive.primitiveCircuit_eventCost, ih]
      simp [ResourcePool.singleton, Nat.add_comm]

theorem nativeProgram_action {w : ℕ} (gates : List (Gate w)) (x : State w) :
    (nativeProgram gates).applyNormalized OracleModel.emptyInterpretation
      (NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm x)) =
      NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm (stepList gates x)) := by
  induction gates generalizing x with
  | nil => simp [nativeProgram, stepList, UnitaryCircuit.applyNormalized]
  | cons g gs ih =>
      rw [nativeProgram, UnitaryCircuit.applyNormalized_seq,
        QubitPrimitive.circuit_applyNormalized_ket, ih]
      rfl

noncomputable def circuit {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w) :=
  nativeProgram (compile p hw)

/-- The event count is projected from the literal native circuit that runs. -/
theorem circuit_event_bound {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w) :
    (circuit p hw).eventCost.card ≤ 2 * k := by
  rw [circuit, nativeProgram_events]
  exact compile_length p hw

/-- Exact native unitary action on a clean computational-basis input. -/
theorem circuit_clean_action {n k : ℕ} (p : Program n k) {w : ℕ} (hw : n + k ≤ w)
    (x : State w) (hclean : CleanFrom n k x) :
    (circuit p hw).applyNormalized OracleModel.emptyInterpretation
      (NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm x)) =
      NormalizedVector.ket ((QubitLayout.canonical w).basisEquiv.symm (classicalRun p hw x)) := by
  rw [circuit, nativeProgram_action, compile_correct p hw x hclean]

end PESS.BooleanCompiler
