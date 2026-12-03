module

public import PESS.WordArithmeticProgram

@[expose] public section

/-!
# Shared-register arithmetic program execution and compilation

A program is a typed sequence of append-only instructions. Its actual graph
compiler keeps intermediate word references, avoiding expression-tree
duplication. Correctness is proved for the complete program, not only its
individual arithmetic gates.
-/

namespace PESS.WordArithmeticProgram

open scoped BigOperators
open Std.Sat Std.Tactic.BVDecide BVExpr.bitblast

set_option maxHeartbeats 2500000

/-- An instruction can access only registers allocated before it. -/
inductive Program (w : ℕ) : ℕ → ℕ → Type
  | done (n : ℕ) : Program w n n
  | step {n m : ℕ} (op : Op w n) (rest : Program w (n + 1) m) : Program w n m

namespace Program

variable {w n m k : ℕ}

def single (op : Op w n) : Program w n (n + 1) := .step op (.done _)

def append {n m k : ℕ} : Program w n m → Program w m k → Program w n k
  | .done _, q => q
  | .step op rest, q => .step op (append rest q)

def steps {n m : ℕ} : Program w n m → ℕ
  | .done _ => 0
  | .step _ rest => rest.steps + 1

def cost {n m : ℕ} : Program w n m → ℕ
  | .done _ => 0
  | .step op rest => op.cost + rest.cost

def eval {n m : ℕ} : Program w n m → (Fin n → BitVec w) → (Fin m → BitVec w)
  | .done _, values => values
  | .step op rest, values => rest.eval (Fin.snoc values (op.eval values))

theorem eval_append (p : Program w n m) (q : Program w m k) (values : Fin n → BitVec w) :
    (p.append q).eval values = q.eval (p.eval values) := by
  induction p with
  | done _ => rfl
  | step op rest ih => exact ih q _

theorem steps_append (p : Program w n m) (q : Program w m k) :
    (p.append q).steps = p.steps + q.steps := by
  induction p with
  | done _ => simp [append, steps]
  | step op rest ih => simp only [append, steps, ih]; omega

theorem cost_append (p : Program w n m) (q : Program w m k) :
    (p.append q).cost = p.cost + q.cost := by
  induction p with
  | done _ => simp [append, cost]
  | step op rest ih => simp only [append, cost, ih]; omega

theorem registers_eq (p : Program w n m) : m = n + p.steps := by
  induction p with
  | done _ => rfl
  | step op rest ih => simp only [steps]; omega


theorem le (p : Program w n m) : n ≤ m := by
  have h := p.registers_eq
  omega

@[simp] theorem eval_single_last (op : Op w n) (values : Fin n → BitVec w) :
    (single op).eval values (Fin.last n) = op.eval values := by simp [single, eval]

@[simp] theorem eval_single_castSucc (op : Op w n) (values : Fin n → BitVec w) (i : Fin n) :
    (single op).eval values i.castSucc = values i := by simp [single, eval]

/-- SSA instructions preserve every previously allocated register. -/
theorem eval_prefix (p : Program w n m) (values : Fin n → BitVec w) (i : Fin n) :
    p.eval values (Fin.castLE p.le i) = values i := by
  induction p with
  | done _ => rfl
  | step op rest ih =>
    have h := ih (Fin.snoc values (op.eval values)) i.castSucc
    have he : Fin.castLE rest.le i.castSucc = Fin.castLE (Program.step op rest).le i := Fin.ext rfl
    rw [he, Fin.snoc_castSucc] at h
    exact h

theorem cost_bound (p : Program w n m) : p.cost ≤ 43 * (w + 1) ^ 2 * p.steps := by
  induction p with
  | done _ => simp [cost, steps]
  | step op rest ih =>
    simp only [cost, steps]
    have h := op.cost_bound
    nlinarith

end Program

variable {α : Type} [Hashable α] [DecidableEq α]
variable {w n m : ℕ}

/-- The live arithmetic registers are references into one actual growing graph. -/
structure Registers (α : Type) [Hashable α] [DecidableEq α] (w n : ℕ) where
  aig : AIG α
  refs : Fin n → AIG.RefVec aig w

namespace Registers

variable [NeZero w]

def extend (s : Registers α w n) (op : Op w n) : Registers α w (n + 1) :=
  let r := compileOp s.aig s.refs op
  ⟨r.aig, Fin.snoc (fun i => (s.refs i).cast r.preserves.size_le) r.out⟩

def Represents (s : Registers α w n) (values : Fin n → BitVec w) (assignment : α → Bool) : Prop :=
  ∀ r i (hi : i < w), AIG.denote assignment ⟨s.aig, (s.refs r).get i hi⟩ = (values r).getLsbD i

theorem extend_represents (s : Registers α w n) (op : Op w n)
    (values : Fin n → BitVec w) (assignment : α → Bool) (h : s.Represents values assignment) :
    (s.extend op).Represents (Fin.snoc values (op.eval values)) assignment := by
  intro r i hi
  refine Fin.lastCases ?_ (fun j => ?_) r
  · simp only [extend, Fin.snoc_last]
    exact compileOp_correct s.aig s.refs op values assignment h i hi
  · simp only [extend, Fin.snoc_castSucc, AIG.RefVec.get_cast]
    have hp := AIG.denote.eq_of_isPrefix (assign := assignment) ⟨s.aig, (s.refs j).get i hi⟩
      (compileOp s.aig s.refs op).aig (compileOp s.aig s.refs op).preserves
    exact hp.trans (h j i hi)

theorem extend_size (s : Registers α w n) (op : Op w n) :
    (s.extend op).aig.decls.size ≤ s.aig.decls.size + op.cost := compileOp_size _ _ _

end Registers

namespace Program

variable [NeZero w]

def compile {n m : ℕ} : Program w n m → Registers α w n → Registers α w m
  | .done _, s => s
  | .step op rest, s => rest.compile (s.extend op)

/-- Every output register of the complete compiled graph has its independently
specified sequential arithmetic value. -/
theorem compile_correct (p : Program w n m) (s : Registers α w n)
    (values : Fin n → BitVec w) (assignment : α → Bool) (h : s.Represents values assignment) :
    (p.compile s).Represents (p.eval values) assignment := by
  induction p with
  | done _ => exact h
  | step op rest ih =>
    exact ih (s.extend op) (Fin.snoc values (op.eval values)) (s.extend_represents op values assignment h)

/-- Graph size grows by the actual instruction costs, including all cache misses. -/
theorem compile_size (p : Program w n m) (s : Registers α w n) :
    (p.compile s).aig.decls.size ≤ s.aig.decls.size + p.cost := by
  induction p with
  | done _ => simp [compile, cost]
  | step op rest ih =>
    have h := ih (s.extend op)
    have he := s.extend_size op
    change (rest.compile (s.extend op)).aig.decls.size ≤ s.aig.decls.size + (op.cost + rest.cost)
    omega

theorem compile_size_polynomial (p : Program w n m) (s : Registers α w n) :
    (p.compile s).aig.decls.size ≤ s.aig.decls.size + 43 * (w + 1) ^ 2 * p.steps :=
  (p.compile_size s).trans (Nat.add_le_add_left p.cost_bound _)

end Program

/-- Consecutive physical input bits store each initial word. -/
def sourceWire (w : ℕ) (r : Fin n) (i : Fin w) : Fin (n * w) :=
  ⟨r.val * w + i.val, by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt r.isLt)
    nlinarith [i.isLt]⟩

def initial (w n : ℕ) : Registers (Fin (n * w)) w n :=
  ⟨AIGArithmetic.initial (n * w), fun r => AIGArithmetic.wordRefs (sourceWire w r)⟩

variable [NeZero w]

def assignment (values : Fin n → BitVec w) (i : Fin (n * w)) : Bool :=
  (values ⟨i.val / w, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne w))).mpr i.isLt⟩).getLsbD (i.val % w)

theorem initial_correct (values : Fin n → BitVec w) :
    (initial w n).Represents values (assignment values) := by
  intro r i hi
  change AIG.denote (assignment values) ⟨AIGArithmetic.initial (n * w),
    (AIGArithmetic.wordRefs (sourceWire w r)).get i hi⟩ = _
  rw [AIGArithmetic.wordRefs_get, AIGArithmetic.inputRef_denote]
  have hdiv : (r.val * w + i) / w = r.val := by
    simp [Nat.add_div, Nat.mul_div_left _ (Nat.pos_of_ne_zero (NeZero.ne w)), Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, show ¬w ≤ i by omega, Nat.pos_of_ne_zero (NeZero.ne w)]
  have hmod : (r.val * w + i) % w = i := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  simp only [assignment, sourceWire, hdiv, hmod]

/-- The complete arithmetic graph is obtained from exactly n*w input-bit atoms. -/
def compiled (p : Program w n m) : Registers (Fin (n * w)) w m := p.compile (initial w n)

theorem compiled_correct (p : Program w n m) (values : Fin n → BitVec w) :
    (compiled p).Represents (p.eval values) (assignment values) :=
  p.compile_correct _ _ _ (initial_correct values)

theorem compiled_size (p : Program w n m) :
    (compiled p).aig.decls.size ≤ n * w + 1 + p.cost := by
  have h := p.compile_size (initial w n)
  simpa only [compiled, initial, AIGArithmetic.initial_size] using h

end PESS.WordArithmeticProgram
