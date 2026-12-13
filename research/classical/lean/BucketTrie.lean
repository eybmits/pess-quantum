import CountedTree

/-!
A finite binary trie with signed, fixed-width keys. An insertion visits
one node per bit plus the final bucket. A lookup follows the same path,
padding absent nodes with empty trees. Lists in a bucket are shared.
-/
namespace PESS.ClassicalTree.Execution.Index
set_option maxHeartbeats 500000

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => decide (x%2 = 1) :: bits n (x/2)

def code (n : ℕ) (x : ℤ) := decide (x < 0) :: bits n x.natAbs

theorem bits_length (n x : ℕ) : (bits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [bits,List.length_cons,ih]

theorem code_length (n : ℕ) (x : ℤ) : (code n x).length = n+1 := by
  simp only [code,List.length_cons,bits_length]

theorem bits_inj (n x y : ℕ) (hx : x < 2^n) (hy : y < 2^n)
    (h : bits n x = bits n y) : x = y := by
  induction n generalizing x y with
  | zero => rw [pow_zero] at hx hy; omega
  | succ n ih =>
    rw [pow_succ] at hx hy
    simp only [bits,List.cons.injEq,decide_eq_decide] at h
    have := ih (x/2) (y/2) (by omega) (by omega) h.2
    omega

theorem code_eq {n : ℕ} {x y : ℤ} (hx : x.natAbs < 2^n) (hy : y.natAbs < 2^n) :
    code n x = code n y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg (code n) h⟩
  simp only [code,List.cons.injEq,decide_eq_decide] at h
  have := bits_inj _ _ _ hx hy h.2
  omega

structure Counted (α : Type) where
  data : α
  ticks : ℕ

inductive Trie (Y : Type) where
  | nil
  | node (bucket : List Y) (left right : Trie Y)

namespace Trie

variable {Y : Type}
def bucket : Trie Y → List Y
  | nil => []
  | node ys _ _ => ys

def left : Trie Y → Trie Y
  | nil => nil
  | node _ l _ => l

def right : Trie Y → Trie Y
  | nil => nil
  | node _ _ r => r

def put (y : Y) : List Bool → Trie Y → Counted (Trie Y)
  | [], t => ⟨node (y :: t.bucket) t.left t.right, 1⟩
  | false::bs, t =>
    let z := put y bs t.left
    ⟨node t.bucket z.data t.right,z.ticks+1⟩
  | true::bs, t =>
    let z := put y bs t.right
    ⟨node t.bucket t.left z.data,z.ticks+1⟩

def get : List Bool → Trie Y → Counted (List Y)
  | [], t => ⟨t.bucket,1⟩
  | false::bs, t =>
    let z := get bs t.left
    ⟨z.data,z.ticks+1⟩
  | true::bs, t =>
    let z := get bs t.right
    ⟨z.data,z.ticks+1⟩

theorem get_nil (k : List Bool) : (get k (nil : Trie Y)).data = [] := by
  induction k with
  | nil => rfl
  | cons b k ih => cases b <;> exact ih

theorem put_ticks (y : Y) (k : List Bool) (t : Trie Y) : (put y k t).ticks = k.length+1 := by
  induction k generalizing t with
  | nil => rfl
  | cons b k ih => cases b <;> simp only [put,ih,List.length_cons]

theorem get_ticks (k : List Bool) (t : Trie Y) : (get k t).ticks = k.length+1 := by
  induction k generalizing t with
  | nil => rfl
  | cons b k ih => cases b <;> simp only [get,ih,List.length_cons]

theorem get_put (y : Y) (k q : List Bool) (t : Trie Y) :
    (get q (put y k t).data).data =
      if k = q then y :: (get q t).data else (get q t).data := by
  induction k generalizing q t with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => cases b <;> simp [get,put,left,right]
  | cons b k ih =>
    cases q with
    | nil => cases b <;> simp [get,put,bucket]
    | cons c q => cases b <;> cases c <;> simp [get,put,left,right,ih]

def index (n : ℕ) (value : Y → ℤ) : List Y → Counted (Trie Y)
  | [] => ⟨nil,0⟩
  | y::ys =>
    let t := index n value ys
    let u := put y (code n (value y)) t.data
    ⟨u.data, t.ticks + u.ticks⟩

theorem index_ticks (n : ℕ) (value : Y → ℤ) (ys : List Y) :
    (index n value ys).ticks = ys.length * (n+2) := by
  induction ys with
  | nil => simp [index]
  | cons y ys ih => simp only [index,ih,put_ticks,code_length,List.length_cons,add_mul,one_mul]

theorem lookup (n : ℕ) (value : Y → ℤ) (ys : List Y) (a : ℤ)
    (ha : a.natAbs < 2^n) (hy : ∀ y ∈ ys, (value y).natAbs < 2^n) :
    (get (code n a) (index n value ys).data).data =
      ys.filter (fun y => decide (value y = a)) := by
  induction ys with
  | nil => exact get_nil _
  | cons y ys ih =>
    rw [index,List.filter_cons]
    simp only [get_put,code_eq (hy y List.mem_cons_self) ha,
      ih (fun z hz => hy z (List.mem_cons_of_mem _ hz)),decide_eq_true_eq]

end Trie
end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.code_eq
#print axioms PESS.ClassicalTree.Execution.Index.Trie.get_put
#print axioms PESS.ClassicalTree.Execution.Index.Trie.index_ticks
#print axioms PESS.ClassicalTree.Execution.Index.Trie.get_ticks
#print axioms PESS.ClassicalTree.Execution.Index.Trie.lookup
