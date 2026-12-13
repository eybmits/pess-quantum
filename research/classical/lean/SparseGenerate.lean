import CountedTree
import Mathlib.Tactic.FinCases

/-!
## Generating exactly the sparse half lists

A recursive call receives the remaining support budget. At zero budget
only the middle digit can be used. At positive budget both nonzero signs
can share the same list of shorter words. The counter charges recursive
nodes, construction of the new word records and list concatenation.
-/
namespace PESS.ClassicalTree.Execution
open Finset

structure Generation (n : ℕ) where
  words : List (Word n)
  steps : ℕ

namespace Generation

variable {n : ℕ}

def prepend (d : Fin 3) (x : Word n) : Word (n+1) :=
  Fin.cons (α := fun _ => Fin 3) d x

theorem prepend_inj {d e : Fin 3} {x y : Word n} :
    prepend d x = prepend e y ↔ d=e ∧ x=y :=
  Fin.cons_inj (α := fun _ => Fin 3)

theorem one_to_one (d : Fin 3) : Function.Injective (prepend (n:=n) d) :=
  fun _ _ he => (prepend_inj.mp he).2

theorem different {d e : Fin 3} (hne : d ≠ e) (l r : List (Word n)) :
    (l.map (prepend d)).Disjoint (r.map (prepend e)) := by
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
  exact hne (prepend_inj.mp (ha.trans hb.symm)).1

theorem mem_prepend (l : List (Word n)) (x : Word n) (d e : Fin 3) :
    prepend d x ∈ l.map (prepend e) ↔ d=e ∧ x∈l := by
  simp only [List.mem_map, prepend_inj]
  exact ⟨fun ⟨y,hy,he,hx⟩ => ⟨he.symm, hx ▸ hy⟩,
    fun ⟨he,hx⟩ => ⟨x,hx,he.symm,rfl⟩⟩

def enumerate : (n : ℕ) → ℕ → Generation n
  | 0, _ => ⟨[Fin.elim0], 1⟩
  | n+1, 0 =>
    let g := enumerate n 0
    ⟨g.words.map (prepend 1), 1 + g.steps + g.words.length⟩
  | n+1, b+1 =>
    let g := enumerate n (b+1)
    let f := enumerate n b
    ⟨g.words.map (prepend 1) ++ (f.words.map (prepend 0) ++ f.words.map (prepend 2)),
      1 + g.steps + f.steps + (2*g.words.length + 3*f.words.length)⟩

theorem unique (n b : ℕ) : (enumerate n b).words.Nodup := by
  induction n generalizing b with
  | zero => simp [enumerate]
  | succ n ih =>
    cases b with
    | zero => exact (ih 0).map (one_to_one _)
    | succ b =>
      rw [enumerate]
      simp only [List.nodup_append',List.disjoint_append_right]
      exact ⟨(ih _).map (one_to_one _),
        ⟨(ih _).map (one_to_one _), (ih _).map (one_to_one _), different (by decide) _ _⟩,
        different (by decide) _ _, different (by decide) _ _⟩

def nonzero (x : Word n) := #{i | x i ≠ 1}

theorem nonzero_prepend (x : Word n) (d : Fin 3) :
    nonzero (prepend d x) = (if d ≠ 1 then 1 else 0) + nonzero x := by
  simp only [nonzero,card_filter]
  rw [Fin.sum_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ]

theorem complete (b : ℕ) (x : Word n) :
    x ∈ (enumerate n b).words ↔ nonzero x ≤ b := by
  induction n generalizing b with
  | zero =>
    have he : x = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
    simp [enumerate, nonzero, he]
  | succ n ih =>
    obtain ⟨d,y,rfl⟩ : ∃ (d : Fin 3) (y : Word n), prepend d y = x :=
      ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
    rw [nonzero_prepend]
    cases b <;> rw [enumerate] <;> simp only [List.mem_append,mem_prepend,ih] <;>
      fin_cases d <;> norm_num <;> omega

theorem positive_length (n b : ℕ) : 0 < (enumerate n b).words.length := by
  induction n generalizing b with
  | zero => simp [enumerate]
  | succ n ih =>
    cases b with
    | zero => simpa [enumerate] using ih 0
    | succ b =>
      simp only [enumerate,List.length_append,List.length_map]
      exact (ih (b+1)).trans_le (Nat.le_add_right _ _)

theorem linear (n b : ℕ) :
    (enumerate n b).steps ≤ 3*(n+1)*(enumerate n b).words.length := by
  induction n generalizing b with
  | zero => simp [enumerate]
  | succ n ih =>
    cases b with
    | zero =>
      rw [enumerate]
      simp only [List.length_map]
      linarith only [ih 0,positive_length n 0]
    | succ b =>
      rw [enumerate]
      simp only [List.length_append,List.length_map]
      linarith only [ih b,ih (b+1),positive_length n (b+1),Nat.zero_le (enumerate n b).steps]

end Generation

def generate (n : ℕ) := Generation.enumerate n ((59717*n+999999)/1000000)

theorem generate_half (n : ℕ) : (generate n).words.toFinset = half n := by
  ext x
  simp only [generate, List.mem_toFinset, Generation.complete, half, mem_filter, mem_univ,
    true_and]
  rfl

theorem generate_nodup (n : ℕ) : (generate n).words.Nodup :=
  Generation.unique n _

theorem generate_cost (n : ℕ) : (generate n).steps ≤ 3*(n+1)*(half n).card := by
  rw [← generate_half,List.toFinset_card_of_nodup (generate_nodup n)]
  exact Generation.linear n _

theorem generate_bound (n m : ℕ) (h : 2*n ≤ m+1) :
    (generate n).steps ≤ 384*(m+1)*cap m := by
  calc
    _ ≤ 3*(m+1)*(128*cap m) := (generate_cost n).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (half_le m n h))
    _ = _ := by ring

#print axioms Generation.complete
#print axioms Generation.linear
#print axioms generate_half
#print axioms generate_nodup
#print axioms generate_cost
#print axioms generate_bound
end PESS.ClassicalTree.Execution
