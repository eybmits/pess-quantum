module

public import PESS.AIGNative
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Add
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Sub
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Mul
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Udiv
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Umod
public import PESS.QuantumAIGArithmeticCost
import all Std.Sat.AIG.Basic

@[expose] public section

namespace PESS.AIGArithmetic

open Std.Sat Std.Tactic.BVDecide BVExpr.bitblast
open PESS.BooleanCompiler PESS.AIGNative

def initialDecl (n : ℕ) (j : Fin (n + 1)) : AIG.Decl (Fin n) :=
  if h : j.val = 0 then .false else .atom ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The actual graph initially consists of one false node and the input bits. -/
def initial (n : ℕ) : AIG (Fin n) where
  decls := Array.ofFn (initialDecl n)
  cache := AIG.Cache.empty
  hdag := by
    intro j l r hj he
    simp only [Array.size_ofFn] at hj
    simp only [Array.getElem_ofFn, initialDecl] at he
    split_ifs at he
  hzero := by simp
  hconst := by simp [initialDecl]

@[simp] theorem initial_size (n : ℕ) : (initial n).decls.size = n + 1 := by simp [initial]

def inputRef {n : ℕ} (i : Fin n) : AIG.Ref (initial n) :=
  ⟨i.val + 1, false, by simp only [initial_size]; omega⟩

theorem inputRef_denote {n : ℕ} (assignment : Fin n → Bool) (i : Fin n) :
    AIG.denote assignment ⟨initial n, inputRef i⟩ = assignment i := by
  have he : (initial n).decls[i.val + 1] = .atom i := by
    simp [initial, initialDecl]
  exact (AIG.denote_idx_atom he).trans (Bool.xor_false _)

def wordRefs {n w : ℕ} (source : Fin w → Fin n) : AIG.RefVec (initial n) w where
  refs := Vector.ofFn (fun i => AIG.Fanin.mk ((source i).val + 1) false)
  hrefs := by intro j hj; simp [initial_size]

@[simp] theorem wordRefs_get {n w : ℕ} (source : Fin w → Fin n) (j : ℕ) (hj : j < w) :
    (wordRefs source).get j hj = inputRef (source ⟨j, hj⟩) := by
  simp [wordRefs, AIG.RefVec.get, inputRef]

def leftSource (w : ℕ) (i : Fin w) : Fin (2 * w) := ⟨i.val, by have := i.isLt; omega⟩
def rightSource (w : ℕ) (i : Fin w) : Fin (2 * w) := ⟨w + i.val, by have := i.isLt; omega⟩

def pairInputs (w : ℕ) : AIG.BinaryRefVec (initial (2 * w)) w :=
  ⟨wordRefs (leftSource w), wordRefs (rightSource w)⟩

def pairAssignment {w : ℕ} (left right : BitVec w) (i : Fin (2 * w)) : Bool :=
  if i.val < w then left.getLsbD i.val else right.getLsbD (i.val - w)

theorem pairInputs_left {w : ℕ} (left right : BitVec w) (j : ℕ) (hj : j < w) :
    AIG.denote (pairAssignment left right) ⟨initial (2 * w), (pairInputs w).lhs.get j hj⟩ =
      left.getLsbD j := by
  rw [show (pairInputs w).lhs = wordRefs (leftSource w) from rfl, wordRefs_get, inputRef_denote]
  simp [pairAssignment, leftSource, hj]

theorem pairInputs_right {w : ℕ} (left right : BitVec w) (j : ℕ) (hj : j < w) :
    AIG.denote (pairAssignment left right) ⟨initial (2 * w), (pairInputs w).rhs.get j hj⟩ =
      right.getLsbD j := by
  rw [show (pairInputs w).rhs = wordRefs (rightSource w) from rfl, wordRefs_get, inputRef_denote]
  simp [pairAssignment, rightSource]

inductive Operation where
  | add | subtract | multiply | divide | remainder
  deriving DecidableEq

def Operation.eval (op : Operation) {w : ℕ} (left right : BitVec w) : BitVec w :=
  match op with
  | .add => left + right
  | .subtract => left - right
  | .multiply => left * right
  | .divide => left / right
  | .remainder => left % right

/-- Literal standard-library bitblasting, starting from exactly the two input words. -/
def graph (op : Operation) (w : ℕ) : AIG.RefVecEntry (Fin (2 * w)) w :=
  match op with
  | .add => blastAdd (initial (2 * w)) (pairInputs w)
  | .subtract => blastSub (initial (2 * w)) (pairInputs w)
  | .multiply => blastMul (initial (2 * w)) (pairInputs w)
  | .divide => blastUdiv (initial (2 * w)) (pairInputs w)
  | .remainder => blastUmod (initial (2 * w)) (pairInputs w)

def refs (op : Operation) (w : ℕ) (i : Fin w) : AIG.Ref (graph op w).aig :=
  (graph op w).vec.get i.val i.isLt

theorem graph_correct (op : Operation) {w : ℕ} (left right : BitVec w) (i : Fin w) :
    AIG.denote (pairAssignment left right) ⟨(graph op w).aig, refs op w i⟩ =
      (op.eval left right).getLsbD i.val := by
  cases op
  · exact denote_blastAdd _ left right _ _ (pairInputs_left left right) (pairInputs_right left right) i.val i.isLt
  · exact denote_blastSub _ left right _ _ (pairInputs_left left right) (pairInputs_right left right) i.val i.isLt
  · exact denote_blastMul _ left right _ _ (pairInputs_left left right) (pairInputs_right left right) i.val i.isLt
  · exact denote_blastUdiv _ left right _ _ (pairInputs_left left right) (pairInputs_right left right) i.val i.isLt
  · exact denote_blastUmod _ left right _ _ (pairInputs_left left right) (pairInputs_right left right) i.val i.isLt

noncomputable def native (op : Operation) (w : ℕ) := AIGNative.circuit (graph op w).aig (refs op w)

theorem native_events (op : Operation) (w : ℕ) :
    (native op w).eventCost.card ≤ 12 * (graph op w).aig.decls.size + 2 * w :=
  AIGNative.circuit_event_bound _ _

theorem graph_size (op : Operation) (w : ℕ) :
    (graph op w).aig.decls.size ≤ 36 * w ^ 2 + 26 * w + 1 := by
  cases op with
  | add =>
      have h := QuantumAIGCost.blastAdd_upper (initial (2 * w)) (pairInputs w)
      simp only [initial_size] at h
      change (blastAdd _ _).aig.decls.size ≤ _
      nlinarith
  | subtract =>
      have h := QuantumAIGVectorCost.blastSub_upper (initial (2 * w)) (pairInputs w)
      simp only [initial_size] at h
      change (blastSub _ _).aig.decls.size ≤ _
      nlinarith
  | multiply =>
      have h := QuantumAIGArithmeticCost.blastMul_upper (initial (2 * w)) (pairInputs w)
      simp only [initial_size] at h
      change (blastMul _ _).aig.decls.size ≤ _
      nlinarith
  | divide =>
      have h := QuantumAIGArithmeticCost.blastUdiv_upper (initial (2 * w)) (pairInputs w)
      simp only [initial_size] at h
      change (blastUdiv _ _).aig.decls.size ≤ _
      nlinarith
  | remainder =>
      have h := QuantumAIGArithmeticCost.blastUmod_upper (initial (2 * w)) (pairInputs w)
      simp only [initial_size] at h
      change (blastUmod _ _).aig.decls.size ≤ _
      nlinarith

/-- All five actual native word operations have a uniform quadratic gate bound. -/
theorem native_quadratic_events (op : Operation) (w : ℕ) :
    (native op w).eventCost.card ≤ 600 * (w + 1) ^ 2 := by
  have h := native_events op w
  have hs := graph_size op w
  nlinarith

theorem native_quadratic_width (op : Operation) (w : ℕ) :
    2 * w + 3 * (graph op w).aig.decls.size + w ≤ 150 * (w + 1) ^ 2 := by
  have h := graph_size op w
  nlinarith

/-- Exact native arithmetic, including division and remainder, with no
arithmetic oracle. The output register is XORed with the specified word. -/
theorem native_output (op : Operation) {w : ℕ} (left right : BitVec w)
    (x : State (2 * w + 3 * (graph op w).aig.decls.size + w))
    (hin : ∀i : Fin (2 * w), read (inputWire (by omega) i) x = pairAssignment left right i)
    (hclean : CleanFrom (2 * w) (3 * (graph op w).aig.decls.size) x) (j : Fin w) :
    read (refOutput (graph op w).aig (refs op w) j).target
      (stepList (AIGNative.code (graph op w).aig (refs op w)) x) =
      (read (refOutput (graph op w).aig (refs op w) j).target x ^^ (op.eval left right).getLsbD j.val) := by
  rw [AIGNative.code_output _ _ (pairAssignment left right) x hin hclean, graph_correct]

end PESS.AIGArithmetic
