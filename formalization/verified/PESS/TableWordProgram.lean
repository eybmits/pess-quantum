module

public import PESS.WordArithmeticNative
public import PESS.FixedMemory

@[expose] public section

/-!
# Shared word programs with the stated fixed-table read primitive

This extension leaves the existing arithmetic instruction set unchanged.
An instruction is either one of its actually bitblasted word operations,
or a coherent read from a captured finite vector. The compiler emits native
arithmetic blocks and fixed-table reads. Its native-event count is the
literal count of the generated arithmetic circuits; table-read events are
counted separately under the manuscript's memory model.

The word-level program semantics and compiled block semantics agree on
every input. Arithmetic blocks use `WordArithmeticNative.native_refines`;
table blocks use the explicit involutive XOR semantics of `FixedMemory`.
This file supplies the backend interface. A particular recursive decoder
still needs its own translation into this instruction language.
-/

namespace PESS.TableWordProgram

open scoped BigOperators
open QuantumAlg

set_option maxRecDepth 2000
set_option maxHeartbeats 1500000

/-- A finite, retained table. Values outside its allocated address range are zero. -/
structure Table (w : ℕ) where
  size : ℕ
  entries : Vector (BitVec w) size

def Table.read {w : ℕ} (t : Table w) (address : BitVec w) : BitVec w :=
  if h : address.toNat < t.size then t.entries[address.toNat] else 0

theorem Table.read_entry {w : ℕ} (t : Table w) (address : BitVec w)
    (h : address.toNat < t.size) : t.read address = t.entries[address.toNat] := by
  simp only [Table.read, h, ↓reduceDIte]

/-- The primitive's reversible action keeps its address and XORs its stored record. -/
def readBasis {w : ℕ} (t : Table w) (x : BitVec w × BitVec w) : BitVec w × BitVec w :=
  (x.1, x.2 ^^^ t.read x.1)

theorem readBasis_involutive {w : ℕ} (t : Table w) : Function.Involutive (readBasis t) := by
  intro x
  apply Prod.ext
  · rfl
  · simp [readBasis, BitVec.xor_assoc]

def readEquiv {w : ℕ} (t : Table w) : (BitVec w × BitVec w) ≃ (BitVec w × BitVec w) where
  toFun := readBasis t
  invFun := readBasis t
  left_inv := readBasis_involutive t
  right_inv := readBasis_involutive t

theorem read_into_zero {w : ℕ} (t : Table w) (address : BitVec w) :
    readBasis t (address, 0) = (address, t.read address) := by
  simp [readBasis]

def bitTable {w : ℕ} (t : Table w) : Fin (2 ^ w) → PESS.FixedMemory.Word w :=
  fun a i => (t.read (BitVec.ofNat w a.val)).getLsbD i.val

def bitRegister {w : ℕ} (x : BitVec w × BitVec w) : PESS.FixedMemory.Register (2 ^ w) w :=
  (⟨x.1.toNat, x.1.isLt⟩, fun i => x.2.getLsbD i.val)

/-- This is precisely the allowed fixed coherent-read operation, bit for bit. -/
theorem read_refines_fixedMemory {w : ℕ} (t : Table w) (x : BitVec w × BitVec w) :
    bitRegister (readBasis t x) = PESS.FixedMemory.readBasis (bitTable t) (bitRegister x) := by
  apply Prod.ext
  · rfl
  · funext i
    simp [bitRegister, readBasis, PESS.FixedMemory.readBasis, bitTable]

inductive Op (w n : ℕ) where
  | arithmetic (op : PESS.WordArithmeticProgram.Op w n)
  | read (table : Table w) (address : Fin n)

def Op.eval {w n : ℕ} (op : Op w n) (values : Fin n → BitVec w) : BitVec w :=
  match op with
  | .arithmetic instruction => instruction.eval values
  | .read table address => table.read (values address)

def Op.capturedRecords {w n : ℕ} : Op w n → ℕ
  | .arithmetic _ => 0
  | .read table _ => table.size

inductive Program (w : ℕ) : ℕ → ℕ → Type
  | done (n : ℕ) : Program w n n
  | step {n m : ℕ} (op : Op w n) (rest : Program w (n + 1) m) : Program w n m

namespace Program

def single {w n : ℕ} (op : Op w n) : Program w n (n + 1) := .step op (.done _)

def append {w n m k : ℕ} : Program w n m → Program w m k → Program w n k
  | .done _, q => q
  | .step op rest, q => .step op (append rest q)

def eval {w n m : ℕ} : Program w n m → (Fin n → BitVec w) → Fin m → BitVec w
  | .done _, values => values
  | .step op rest, values => rest.eval (Fin.snoc values (op.eval values))

def steps {w n m : ℕ} : Program w n m → ℕ
  | .done _ => 0
  | .step _ rest => rest.steps + 1

def capturedRecords {w n m : ℕ} : Program w n m → ℕ
  | .done _ => 0
  | .step op rest => op.capturedRecords + rest.capturedRecords

theorem registers_eq {w n m : ℕ} (p : Program w n m) : m = n + p.steps := by
  induction p with
  | done _ => rfl
  | step op rest ih => simp only [steps]; omega

theorem le {w n m : ℕ} (p : Program w n m) : n ≤ m := by
  have h := p.registers_eq
  omega

theorem eval_append {w n m k : ℕ} (p : Program w n m) (q : Program w m k)
    (values : Fin n → BitVec w) : (p.append q).eval values = q.eval (p.eval values) := by
  induction p with
  | done _ => rfl
  | step op rest ih => exact ih q _

theorem steps_append {w n m k : ℕ} (p : Program w n m) (q : Program w m k) :
    (p.append q).steps = p.steps + q.steps := by
  induction p with
  | done _ => simp [append, steps]
  | step op rest ih => simp only [append, steps, ih]; omega

theorem capturedRecords_append {w n m k : ℕ} (p : Program w n m) (q : Program w m k) :
    (p.append q).capturedRecords = p.capturedRecords + q.capturedRecords := by
  induction p with
  | done _ => simp [append, capturedRecords]
  | step op rest ih => simp only [append, capturedRecords, ih]; omega

theorem eval_prefix {w n m : ℕ} (p : Program w n m) (values : Fin n → BitVec w) (i : Fin n) :
    p.eval values (Fin.castLE p.le i) = values i := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
      have h := ih (Fin.snoc values (op.eval values)) i.castSucc
      have he : Fin.castLE rest.le i.castSucc = Fin.castLE (Program.step op rest).le i := Fin.ext rfl
      rw [he, Fin.snoc_castSucc] at h
      exact h

end Program

/-- Embed an already verified arithmetic block without changing its instructions. -/
def arithmetic {w n m : ℕ} : PESS.WordArithmeticProgram.Program w n m → Program w n m
  | .done n => .done n
  | .step op rest => .step (.arithmetic op) (arithmetic rest)

theorem arithmetic_eval {w n m : ℕ} (p : PESS.WordArithmeticProgram.Program w n m)
    (values : Fin n → BitVec w) : (arithmetic p).eval values = p.eval values := by
  induction p with
  | done _ => rfl
  | step op rest ih => exact ih _

theorem arithmetic_steps {w n m : ℕ} (p : PESS.WordArithmeticProgram.Program w n m) :
    (arithmetic p).steps = p.steps := by
  induction p with
  | done _ => rfl
  | step op rest ih => simp only [arithmetic, Program.steps, PESS.WordArithmeticProgram.Program.steps, ih]

/-- Native arithmetic code and an explicitly identified memory primitive are
the only target blocks. There is no arbitrary-function oracle constructor. -/
inductive Block (w n : ℕ) where
  | native (code : PESS.WordArithmeticProgram.Program w n (n + 1))
  | fixedRead (table : Table w) (address : Fin n)

def Block.eval {w n : ℕ} (b : Block w n) (values : Fin n → BitVec w) : BitVec w :=
  match b with
  | .native code => code.eval values (Fin.last n)
  | .fixedRead table address => (readBasis table (values address, 0)).2

def outputWord {w n : ℕ} : Fin w → Fin (n + 1) × Fin w := fun i => (Fin.last n, i)

/-- This counter inspects the actual generated native circuit, not an asserted cost. -/
noncomputable def Block.nativeEvents {w n : ℕ} [NeZero w] : Block w n → ℕ
  | .native code => (PESS.WordArithmeticNative.native code outputWord).eventCost.card
  | .fixedRead _ _ => 0

def Block.tableReads {w n : ℕ} : Block w n → ℕ
  | .native _ => 0
  | .fixedRead _ _ => 1

def compileOp {w n : ℕ} : Op w n → Block w n
  | .arithmetic op => .native (.single op)
  | .read table address => .fixedRead table address

theorem compileOp_correct {w n : ℕ} (op : Op w n) (values : Fin n → BitVec w) :
    (compileOp op).eval values = op.eval values := by
  cases op with
  | arithmetic op => exact PESS.WordArithmeticProgram.Program.eval_single_last op values
  | read table address =>
      exact congrArg Prod.snd (read_into_zero table (values address))

theorem compileOp_nativeEvents {w n : ℕ} [NeZero w] (op : Op w n) :
    (compileOp op).nativeEvents ≤ 12 * (n * w + 1 + 43 * (w + 1) ^ 2) + 2 * w := by
  cases op with
  | arithmetic op =>
      have h := PESS.WordArithmeticNative.native_event_bound
        (PESS.WordArithmeticProgram.Program.single op) (outputWord (w := w) (n := n))
      simpa only [compileOp, Block.nativeEvents, PESS.WordArithmeticProgram.Program.single,
        PESS.WordArithmeticProgram.Program.steps, Nat.zero_add, Nat.mul_one] using h
  | read table address => simp [compileOp, Block.nativeEvents]

inductive Compiled (w : ℕ) : ℕ → ℕ → Type
  | done (n : ℕ) : Compiled w n n
  | step {n m : ℕ} (block : Block w n) (rest : Compiled w (n + 1) m) : Compiled w n m

namespace Compiled

def eval {w n m : ℕ} : Compiled w n m → (Fin n → BitVec w) → Fin m → BitVec w
  | .done _, values => values
  | .step block rest, values => rest.eval (Fin.snoc values (block.eval values))

noncomputable def nativeEvents {w n m : ℕ} [NeZero w] : Compiled w n m → ℕ
  | .done _ => 0
  | .step block rest => block.nativeEvents + rest.nativeEvents

def tableReads {w n m : ℕ} : Compiled w n m → ℕ
  | .done _ => 0
  | .step block rest => block.tableReads + rest.tableReads

end Compiled

def compile {w n m : ℕ} : Program w n m → Compiled w n m
  | .done n => .done n
  | .step op rest => .step (compileOp op) (compile rest)

/-- Every source register has the same value after executing the compiled blocks. -/
theorem compile_correct {w n m : ℕ} (p : Program w n m) (values : Fin n → BitVec w) :
    (compile p).eval values = p.eval values := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
      simp only [compile, Compiled.eval, Program.eval, compileOp_correct, ih]

/-- Literal native gate events for all arithmetic blocks, polynomial in word
width and program length; coherent memory reads remain a separate counter. -/
theorem compile_nativeEvents {w n m : ℕ} [NeZero w] (p : Program w n m) :
    (compile p).nativeEvents ≤
      (12 * (m * w + 1 + 43 * (w + 1) ^ 2) + 2 * w) * p.steps := by
  induction p with
  | done _ => simp [compile, Compiled.nativeEvents, Program.steps]
  | @step n m op rest ih =>
      have ho := compileOp_nativeEvents op
      have hn : n * w ≤ m * w := Nat.mul_le_mul_right w (by have := rest.le; omega)
      simp only [compile, Compiled.nativeEvents, Program.steps]
      nlinarith

theorem compile_tableReads {w n m : ℕ} (p : Program w n m) :
    (compile p).tableReads ≤ p.steps := by
  induction p with
  | done _ => simp [compile, Compiled.tableReads, Program.steps]
  | step op rest ih =>
      cases op <;> simp only [compile, Compiled.tableReads, compileOp,
        Block.tableReads, Program.steps] <;> omega

end PESS.TableWordProgram
