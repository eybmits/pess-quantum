import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Binary joins and recovery of a collision

Finite sets record the representations themselves, so equal weights do
not collapse different representations. We specify a join extensionally
by its matching pairs. The development does not model sorting or its cost.
-/
namespace PESS.ClassicalTree
open Finset Classical
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 3

/-- Digits 0,1,2 represent the signs -1,0,1. -/
def sign (u : Fin 3) : ℤ := (u.val : ℤ) - 1

def sparse {n : ℕ} (x : Word n) : Prop :=
  (univ.filter fun i => x i ≠ 1).card ≤ (59717 * n + 999999) / 1000000

def half (n : ℕ) : Finset (Word n) := univ.filter sparse

/-- Each row retains both halves. A higher block is an ordered pair. -/
abbrev Block (t u : ℕ) : ℕ → Type
  | 0 => Word t × Word u
  | k+1 => Block t u k × Block t u k

variable {t u : ℕ}

/-- The sum of the signed rows in a block. -/
def total : (k : ℕ) → Block t u k → Fin (t + u) → ℤ
  | 0, x => fun i => sign (Fin.append x.1 x.2 i)
  | k+1, x => fun i => total k x.1 i + total k x.2 i

/-- The full column, including the order of its entries. -/
def column : (k : ℕ) → Block t u k → Fin (t + u) → List (Fin 3)
  | 0, x => fun i => [Fin.append x.1 x.2 i]
  | k+1, x => fun i => column k x.1 i ++ column k x.2 i

/-- A direct integer entropy test on observed columns. -/
def entropy {m : ℕ} (x : Fin m → List (Fin 3)) (num : ℕ) : Prop :=
  let c (y : List (Fin 3)) := (univ.filter fun i => x i = y).card
  m^(100000*m) ≤ 2^(num*m) * ∏ y ∈ univ.image x, c y ^ (100000*c y)

def passes (k : ℕ) (x : Block t u k) : Prop :=
  (k = 1 → entropy (column k x) 77131) ∧ (k = 2 → entropy (column k x) 153929)

structure Input (t u : ℕ) where
  a : Fin (t + u + 6) → ℕ
  modulus : ℕ → ℕ
  label : ℕ → ℕ → ℕ

variable (P : Input t u)

def dot {m : ℕ} (a : Fin (m + 6) → ℕ) (d : Fin m → ℤ) : ℤ :=
  ∑ i, (a (i.castAdd 6) : ℤ) * d i

def wt (k : ℕ) (x : Block t u k) : ℤ := dot P.a (total k x)

/-- At the first join, the weights of the two halves add to the row weight. -/
theorem wt_row (x : Block t u 0) :
    wt P 0 x =
      (∑ i, (P.a ((Fin.castAdd u i).castAdd 6) : ℤ) * sign (x.1 i)) +
      (∑ i, (P.a ((Fin.natAdd t i).castAdd 6) : ℤ) * sign (x.2 i)) := by
  simp only [wt, dot, total, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem column_length (k : ℕ) (x : Block t u k) (i : Fin (t + u)) :
    (column k x i).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [column, List.length_append, ih, pow_succ, Nat.mul_two]

theorem column_sum (k : ℕ) (x : Block t u k) (i : Fin (t + u)) :
    ((column k x i).map sign).sum = total k x i := by
  induction k with
  | zero => simp [column, total]
  | succ k ih => simp only [column, List.map_append, List.sum_append, ih, total]

theorem wt_pair (k : ℕ) (x : Block t u k × Block t u k) :
    wt P (k+1) x = wt P k x.1 + wt P k x.2 := by
  simp only [wt, dot, total, mul_add, Finset.sum_add_distrib]

def agrees (k j : ℕ) (x : Block t u k) : Prop :=
  wt P k x % (P.modulus k : ℤ) = P.label k j

/-- Independent specification of all constraints below and at a node. -/
def valid : (k j : ℕ) → Block t u k → Prop
  | 0, j, x => (sparse x.1 ∧ sparse x.2) ∧ agrees P 0 j x
  | k+1, j, x =>
    ((valid k (2*j) x.1 ∧ valid k (2*j+1) x.2) ∧ agrees P (k+1) j x) ∧ passes (k+1) x

/-- Largest number of generated pairs at any one join, before rejection. -/
structure Run (X : Type) where
  out : Finset X
  peak : ℕ

def join {X Y : Type} (l : Run X) (r : Run Y) (matchesAt keep : X × Y → Prop) :
    Run (X × Y) :=
  let pairs := (l.out ×ˢ r.out).filter matchesAt
  ⟨pairs.filter keep, max pairs.card (max l.peak r.peak)⟩

theorem mem_join {X Y : Type} (l : Run X) (r : Run Y) (f g : X × Y → Prop) (x : X × Y) :
    x ∈ (join l r f g).out ↔ ((x.1 ∈ l.out ∧ x.2 ∈ r.out) ∧ f x) ∧ g x := by
  simp only [join, mem_filter, mem_product]

theorem peak_iff {X Y : Type} (l : Run X) (r : Run Y) (f g : X × Y → Prop) (C : ℕ) :
    (join l r f g).peak ≤ C ↔
      ((l.out ×ˢ r.out).filter f).card ≤ C ∧ l.peak ≤ C ∧ r.peak ≤ C := by
  simp only [join, max_le_iff]

def search : (k j : ℕ) → Run (Block t u k)
  | 0, j => join ⟨half t, 0⟩ ⟨half u, 0⟩ (agrees P 0 j) (fun _ => True)
  | k+1, j => join (search k (2*j)) (search k (2*j+1))
      (fun x => (wt P k x.1 + wt P k x.2) % (P.modulus (k+1) : ℤ) = P.label (k+1) j)
      (passes (k+1))

theorem mem_search (k j : ℕ) (x : Block t u k) :
    x ∈ (search P k j).out ↔ valid P k j x := by
  induction k generalizing j with
  | zero => simp [search, mem_join, half, valid]
  | succ k ih =>
    rw [search, mem_join, ih, ih, valid]
    simp only [agrees, wt_pair]


def ternary {m : ℕ} (d : Fin m → ℤ) := ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1

/-- Two child trees of eight rows. The last join uses integer weights. -/
def root : Run (Block t u 4) :=
  join (search P 3 0) (search P 3 1)
    (fun x => wt P 3 x.1 + wt P 3 x.2 = 0)
    (fun x => ternary (total 4 x) ∧ total 4 x ≠ 0)

/-- Soundness and completeness of the uncapped sixteen-row search. -/
theorem mem_root (x : Block t u 4) :
    x ∈ (root P).out ↔
      ((valid P 3 0 x.1 ∧ valid P 3 1 x.2) ∧ wt P 4 x = 0) ∧
        ternary (total 4 x) ∧ total 4 x ≠ 0 := by
  rw [root, mem_join, mem_search, mem_search, wt_pair P 3]

/-- Abort a run whose generated pairs exceed the given integer cap. -/
def capped (C : ℕ) : Finset (Block t u 4) :=
  if (root P).peak ≤ C then (root P).out else ∅

theorem mem_capped (C : ℕ) (x : Block t u 4) :
    x ∈ capped P C ↔ (root P).peak ≤ C ∧
      ((valid P 3 0 x.1 ∧ valid P 3 1 x.2) ∧ wt P 4 x = 0) ∧
        ternary (total 4 x) ∧ total 4 x ≠ 0 := by
  rw [← mem_root P x]
  unfold capped
  split <;> simp_all

variable {m : ℕ}

/-- The embedding leaves the last six seed weights unused. -/
def positions (d : Fin m → ℤ) (s : ℤ) : Finset (Fin (m + 6)) :=
  (univ.filter fun i => d i = s).map (Fin.castAddEmb 6)

theorem mem_positions (d : Fin m → ℤ) (s : ℤ) (i : Fin m) :
    i.castAdd 6 ∈ positions d s ↔ d i = s := by
  change Fin.castAddEmb 6 i ∈ _ ↔ _
  simp [positions]

theorem difference (a : Fin (m + 6) → ℕ) (d : Fin m → ℤ) (h : ternary d) :
    dot a d =
    ((∑ i ∈ positions d 1, a i : ℕ) : ℤ) - ((∑ i ∈ positions d (-1), a i : ℕ) : ℤ) := by
  simp only [positions, sum_map, Nat.cast_sum, sum_filter, ← sum_sub_distrib, dot]
  apply Finset.sum_congr rfl
  intro i _
  have he : (Fin.castAddEmb 6) i = i.castAdd 6 := rfl
  rcases h i with hi | hi | hi <;> simp [hi, he]

theorem positions_disjoint (d : Fin m → ℤ) :
    Disjoint (positions d 1) (positions d (-1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  have hn := (mem_positions d (-1) i).mp hy
  have hp := (Finset.mem_filter.mp hi).2
  omega

theorem positions_ne (d : Fin m → ℤ) (h : ternary d) (hne : d ≠ 0) :
    positions d 1 ≠ positions d (-1) := by
  intro he
  apply hne
  funext i
  have hi := mem_positions d 1 i
  rw [he, mem_positions] at hi
  change d i = 0
  rcases h i with h₀ | h₀ | h₀
  · have := hi.mp h₀
    omega
  · exact h₀
  · have := hi.mpr h₀
    omega

/-- Every returned representation yields a collision on the original
list of weights. The two subsets are disjoint and distinct. -/
theorem recover (C : ℕ) (x : Block t u 4) (hx : x ∈ capped P C) :
    let d := total 4 x
    Disjoint (positions d 1) (positions d (-1)) ∧
    positions d 1 ≠ positions d (-1) ∧
    ∑ i ∈ positions d 1, P.a i = ∑ i ∈ positions d (-1), P.a i := by
  obtain ⟨_, ⟨_, hd⟩, ht, hn⟩ := (mem_capped P C x).mp hx
  refine ⟨positions_disjoint _, positions_ne _ ht hn, ?_⟩
  unfold wt at hd
  rw [difference _ _ ht] at hd
  exact_mod_cast sub_eq_zero.mp hd

set_option pp.fullNames true
#print axioms wt_row
#print axioms column_length
#print axioms column_sum
#print axioms wt_pair
#print axioms peak_iff
#print axioms mem_join
#print axioms mem_search
#print axioms mem_root
#print axioms mem_capped
#print axioms difference
#print axioms positions_disjoint
#print axioms positions_ne
#print axioms recover

end
end PESS.ClassicalTree
