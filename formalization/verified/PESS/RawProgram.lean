module

public import PESS.SignedWord

@[expose] public section

/-!+# Integer straight-line syntax for numerical extraction

This source language contains only explicit signed integer arithmetic,
comparison, and selection. Every operand is a previously allocated register.
Public bounded loops are unrolled by composing these programs. The source
semantics uses mathematical integers; finite-word lowering is a separate
correctness theorem with an explicit trace-range contract.
-/

namespace PESS.RawProgram

inductive Op (n : ℕ) where
  | const (value : ℤ)
  | copy (source : Fin n)
  | add (left right : Fin n)
  | subtract (left right : Fin n)
  | multiply (left right : Fin n)
  | divide (left right : Fin n)
  | remainder (left right : Fin n)
  | less (left right : Fin n)
  | select (condition left right : Fin n)

def Op.eval {n : ℕ} (op : Op n) (values : Fin n → ℤ) : ℤ :=
  match op with
  | .const v => v
  | .copy i => values i
  | .add i j => values i + values j
  | .subtract i j => values i - values j
  | .multiply i j => values i * values j
  | .divide i j => values i / values j
  | .remainder i j => values i % values j
  | .less i j => if values i < values j then 1 else 0
  | .select c i j => if values c % 2 = 1 then values i else values j

def extend {n : ℕ} (values : Fin n → ℤ) (value : ℤ) (i : Fin (n + 1)) : ℤ :=
  if h : i.val < n then values ⟨i.val, h⟩ else value

@[simp] theorem extend_old {n : ℕ} (values : Fin n → ℤ) (value : ℤ) (i : Fin n) :
    extend values value i.castSucc = values i := by simp [extend, i.isLt]

@[simp] theorem extend_last {n : ℕ} (values : Fin n → ℤ) (value : ℤ) :
    extend values value (Fin.last n) = value := by simp [extend]

theorem extend_eq_snoc {n : ℕ} (values : Fin n → ℤ) (value : ℤ) :
    extend values value = Fin.snoc values value := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

inductive Program : ℕ → ℕ → Type where
  | done (n : ℕ) : Program n n
  | step {n m : ℕ} (op : Op n) (rest : Program (n + 1) m) : Program n m

namespace Program

def single {n : ℕ} (op : Op n) : Program n (n + 1) := .step op (.done _)

def append {n m k : ℕ} : Program n m → Program m k → Program n k
  | .done _, q => q
  | .step op rest, q => .step op (append rest q)

def steps {n m : ℕ} : Program n m → ℕ
  | .done _ => 0
  | .step _ rest => rest.steps + 1

def eval {n m : ℕ} : Program n m → (Fin n → ℤ) → (Fin m → ℤ)
  | .done _, values => values
  | .step op rest, values => rest.eval (extend values (op.eval values))

theorem registers_eq {n m : ℕ} (p : Program n m) : m = n + p.steps := by
  induction p with
  | done _ => rfl
  | step op rest ih => simp only [steps]; omega

theorem le {n m : ℕ} (p : Program n m) : n ≤ m := by have := p.registers_eq; omega

theorem eval_prefix {n m : ℕ} (p : Program n m) (values : Fin n → ℤ) (i : Fin n) :
    (p.eval values) (Fin.castLE p.le i) = values i := by
  induction p with
  | done _ => rfl
  | @step n m op rest ih =>
      have he : Fin.castLE (Program.step op rest).le i = Fin.castLE rest.le i.castSucc := rfl
      rw [he, eval, ih, extend_old]

theorem eval_append {n m k : ℕ} (p : Program n m) (q : Program m k) (values : Fin n → ℤ) :
    (p.append q).eval values = q.eval (p.eval values) := by
  induction p with
  | done _ => rfl
  | step op rest ih => exact ih q _

theorem steps_append {n m k : ℕ} (p : Program n m) (q : Program m k) :
    (p.append q).steps = p.steps + q.steps := by
  induction p with
  | done _ => simp [append, steps]
  | step op rest ih => simp only [append, steps, ih]; omega

end Program

structure Build (n : ℕ) (Result : ℕ → Type) where
  out : ℕ
  code : Program n out
  result : Result out

namespace Build

def pure {n : ℕ} {Result : ℕ → Type} (r : Result n) : Build n Result := ⟨n, .done n, r⟩

def append {n : ℕ} {A B : ℕ → Type} (first : Build n A) (second : Build first.out B) : Build n B :=
  ⟨second.out, first.code.append second.code, second.result⟩

def emit {n : ℕ} (op : Op n) : Build n Fin := ⟨n + 1, .single op, Fin.last n⟩

def map {n : ℕ} {A B : ℕ → Type} (f : ∀m, A m → B m) (p : Build n A) : Build n B :=
  ⟨p.out, p.code, f p.out p.result⟩

@[simp] theorem emit_value {n : ℕ} (op : Op n) (values : Fin n → ℤ) :
    ((emit op).code.eval values) (emit op).result = op.eval values := by
  simp [emit, Program.single, Program.eval]

theorem append_eval {n : ℕ} {A B : ℕ → Type} (first : Build n A) (second : Build first.out B)
    (values : Fin n → ℤ) :
    (first.append second).code.eval values = second.code.eval (first.code.eval values) :=
  Program.eval_append _ _ _

end Build

def lift {n : ℕ} (i : Fin n) (extra : ℕ) : Fin (n + extra) := Fin.castLE (by omega) i

def new {n extra : ℕ} (j : ℕ) (hj : j < extra) : Fin (n + extra) := ⟨n + j, by omega⟩

end PESS.RawProgram
