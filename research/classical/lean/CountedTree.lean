import SparseCount
import Mathlib.Tactic.Linarith

/-! Indexed record accounting for the sixteen-row tree.

A batch contains the retained records, or a stop signal. Charge one
record for each half entry, bucket insertion, query, examined match,
and output inspection. An indexed join visits only matching pairs. Its
cursor stops at the (C+1)-st match, even if all the filters reject.
These are record counts, not a compilation to word operations.
-/
namespace PESS.ClassicalTree.Execution
open Finset Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X Y : Type}

/-- Matching pairs grouped by the left record's lookup key. -/
def buckets (l : Finset X) (r : Finset Y) (key : X → ℤ) (value : Y → ℤ) :=
  l.biUnion fun x => (r.filter fun y => value y = key x).image (Prod.mk x)

theorem bucket_pairs (l : Finset X) (r : Finset Y) (key : X → ℤ) (value : Y → ℤ) :
    buckets l r key value = (l ×ˢ r).filter (fun xy => value xy.2 = key xy.1) := by
  ext ⟨x,y⟩
  simp [buckets, and_assoc, and_left_comm, and_comm]

/-- At most one extra match is read, and only to signal overflow. -/
def inspect (C : ℕ) (s : Finset X) := s.toList.take (C+1)

theorem inspect_length (C : ℕ) (s : Finset X) :
    (inspect C s).length = min (C+1) s.card := by simp [inspect]

structure Batch (X : Type) where
  result : Option (Finset X)
  visits : ℕ

def fetch (s : Finset X) : Batch X := ⟨some s, s.card⟩

def combine (C : ℕ) (l : Batch X) (r : Batch Y) (key : X → ℤ) (value : Y → ℤ)
    (keep : X × Y → Prop) : Batch (X × Y) :=
  match l.result, r.result with
  | some a, some b =>
    let read := inspect C (buckets a b key value)
    ⟨if read.length ≤ C then some (read.toFinset.filter keep) else none,
     l.visits + r.visits + a.card + b.card + read.length⟩
  | _, _ => ⟨none, l.visits + r.visits⟩

def agreesWith (C : ℕ) (l : Batch X) (s : Run X) :=
  l.result = if s.peak ≤ C then some s.out else none

def bounded (B : ℕ) (l : Batch X) := ∀ a, l.result = some a → a.card ≤ B

theorem combine_correct {C : ℕ} {l : Batch X} {r : Batch Y}
    {s : Run X} {t : Run Y} (hl : agreesWith C l s) (hr : agreesWith C r t)
    (key : X → ℤ) (value : Y → ℤ) (f g : X × Y → Prop)
    (equiv : ∀ x y, value y = key x ↔ f (x,y)) :
    agreesWith C (combine C l r key value g) (join s t f g) := by
  have he : buckets s.out t.out key value = (s.out ×ˢ t.out).filter f := by
    rw [bucket_pairs]
    ext ⟨x,y⟩
    simp only [mem_filter, equiv]
  unfold agreesWith at *
  simp only [peak_iff, combine, hl, hr]
  by_cases hs : s.peak ≤ C
  · by_cases ht : t.peak ≤ C
    · simp only [hs, ht, ↓reduceIte, and_true, he, inspect_length]
      by_cases hp : ((s.out ×ˢ t.out).filter f).card ≤ C
      · have hk : ((s.out ×ˢ t.out).filter f).toList.length ≤ C + 1 := by
          rw [length_toList]; omega
        simp [hp, inspect, List.take_of_length_le hk, join]
      · simp [hp, min_eq_left (show C+1 ≤ ((s.out ×ˢ t.out).filter f).card by omega)]
    · simp [ht,hs]
  · simp [hs]

theorem combine_budget {B C : ℕ} {l : Batch X} {r : Batch Y}
    (hc : C ≤ B) (hl : bounded B l) (hr : bounded B r)
    (key : X → ℤ) (value : Y → ℤ) (g : X × Y → Prop) :
    bounded B (combine C l r key value g) ∧
    (combine C l r key value g).visits ≤ l.visits + r.visits + (3*B+1) := by
  unfold combine
  cases h₁ : l.result <;> cases h₂ : r.result <;>
    simp only [bounded, reduceCtorEq, false_implies, implies_true,
      true_and, Nat.le_add_right]
  rename_i a b
  constructor
  · intro s hs
    split at hs
    · rename_i h
      cases Option.some.inj hs
      exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (h.trans hc))
    · contradiction
  · have := hl a h₁
    have := hr b h₂
    rw [inspect_length]
    omega

variable {t u : ℕ} (P : Input t u)

def modular (C j : ℕ) (l : Batch X) (r : Batch Y) (a : X → ℤ) (b : Y → ℤ)
    (q : ℕ) (keep : X × Y → Prop) :=
  combine C l r (fun x => ((j:ℤ) - a x) % (q:ℤ)) (fun y => b y % (q:ℤ)) keep

theorem residue {q j : ℕ} (hj : j < q) (a b : ℤ) :
    b % (q:ℤ) = ((j:ℤ) - a) % (q:ℤ) ↔ (a+b) % (q:ℤ) = (j:ℤ) := by
  have h : (j:ℤ) % (q:ℤ) = j := Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · intro hb
    rw [Int.add_emod, hb, ← Int.add_emod, add_sub_cancel, h]
  · intro hab
    conv_rhs => rw [← hab, Int.emod_sub_emod]
    simp

def firstWeight (x : Word t) := ∑ i, (P.a ((Fin.castAdd u i).castAdd 6) : ℤ) * sign (x i)
def lastWeight (y : Word u) := ∑ i, (P.a ((Fin.natAdd t i).castAdd 6) : ℤ) * sign (y i)

def build (C : ℕ) : (k j : ℕ) → Batch (Block t u k)
  | 0,j => modular C (P.label 0 j) (fetch (half t)) (fetch (half u))
      (firstWeight P) (lastWeight P) (P.modulus 0) (fun _ => True)
  | k+1,j => modular C (P.label (k+1) j) (build C k (2*j)) (build C k (2*j+1))
      (wt P k) (wt P k) (P.modulus (k+1)) (passes (k+1))

def run (C : ℕ) : Batch (Block t u 4) :=
  combine C (build P C 3 0) (build P C 3 1) (fun x => -wt P 3 x) (wt P 3)
    (fun x => ternary (total 4 x) ∧ total 4 x ≠ 0)

def output (C : ℕ) := ((run P C).result).getD ∅

theorem correct (C : ℕ) (hj : ∀ i j, P.label i j < P.modulus i) :
    output P C = capped P C := by
  have h : ∀ k j, agreesWith C (build P C k j) (search P k j) := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [build, search, modular]
      apply combine_correct (by simp [agreesWith, fetch]) (by simp [agreesWith, fetch])
      intro x y
      rw [residue (hj 0 j), agrees, wt_row]
      rfl
    | succ k ih =>
      intro j
      rw [build, search, modular]
      apply combine_correct (ih _) (ih _)
      intro x y
      exact residue (hj _ _) _ _
  have hr : agreesWith C (run P C) (root P) := by
    unfold run root
    apply combine_correct (h 3 0) (h 3 1)
    intro x y
    dsimp
    omega
  unfold output capped
  rw [hr]
  split <;> rfl

/-- Complete batch count for each subtree including all failed histories. -/
theorem build_cost (C B : ℕ) (hc : C ≤ B) (ht : (half t).card ≤ B)
    (hu : (half u).card ≤ B) (k j : ℕ) :
    bounded B (build P C k j) ∧ (build P C k j).visits + (3*B+1) ≤ 2^k * (8*B+2) := by
  induction k generalizing j with
  | zero =>
    have hl : bounded B (fetch (half t)) := by simpa [bounded, fetch] using ht
    have hr : bounded B (fetch (half u)) := by simpa [bounded, fetch] using hu
    rw [build, modular]
    refine ⟨(combine_budget hc hl hr _ _ _).1, ?_⟩
    apply (Nat.add_le_add_right (combine_budget hc hl hr _ _ _).2 _).trans
    simp only [fetch, pow_zero, one_mul]
    omega
  | succ k ih =>
    obtain ⟨hl, il⟩ := ih (2*j)
    obtain ⟨hr, ir⟩ := ih (2*j+1)
    rw [build, modular, pow_succ, Nat.mul_right_comm (2^k) 2]
    refine ⟨(combine_budget hc hl hr _ _ _).1, ?_⟩
    apply (Nat.add_le_add_right (combine_budget hc hl hr _ _ _).2 _).trans
    omega

def cap (m : ℕ) := (m+1)^300 * 2^((19980*m+99999)/100000)

theorem cap_pos (m : ℕ) : 0 < cap m := by unfold cap; positivity

theorem half_le (m n : ℕ) (h : 2*n ≤ m+1) :
    (half n).card ≤ 128 * cap m := by
  apply (half_card n).trans
  calc
    _ ≤ 2 ^ (7 + (19980*m+99999)/100000) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 128 * cap m := by
      rw [pow_add]
      exact Nat.mul_le_mul_left 128 (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

theorem record_bound {m : ℕ} (ht : 2*t ≤ m+1) (hu : 2*u ≤ m+1) :
    (run P (cap m)).visits + (output P (cap m)).card ≤ 20000 * cap m := by
  have hp := cap_pos m
  have hc : cap m ≤ 128 * cap m := by omega
  obtain ⟨hl,il⟩ := build_cost P _ _ hc (half_le m t ht) (half_le m u hu) 3 0
  obtain ⟨hr,ir⟩ := build_cost P _ _ hc (half_le m t ht) (half_le m u hu) 3 1
  have h : bounded (128*cap m) (run P (cap m)) ∧ (run P (cap m)).visits ≤
      (build P (cap m) 3 0).visits + (build P (cap m) 3 1).visits + (3*(128*cap m)+1) :=
    combine_budget hc hl hr _ _ _
  have hout : (output P (cap m)).card ≤ 128*cap m := by
    unfold output
    cases he : (run P (cap m)).result with
    | none => simp
    | some s => exact h.1 s he
  omega

set_option pp.fullNames true
#print axioms build_cost
#print axioms record_bound
#print axioms correct
#print axioms combine_budget
end
end PESS.ClassicalTree.Execution
