import Analysis.IntegerKey
import Mathlib.Data.List.FinRange

/-! Classical lift of a measured prefix pair. The returned lists contain the
original coordinates and can be read directly as the witness. -/
namespace PESS.IntegerSmallLiftWork
open IntegerLift IntegerStructure

def selected {l : ℕ} (s : Fin l → Bool) : Finset (Fin l) := Finset.univ.filter (fun i => s i)

def walkSum {l : ℕ} (a : Fin l → ℕ) (s : Fin l → Bool) : List (Fin l) → ℕ × ℕ
  | [] => (0,1)
  | i::is =>
    let rest := walkSum a s is
    ((if s i then a i else 0)+rest.1,rest.2+4)

private theorem walk_value {l : ℕ} (a : Fin l → ℕ) (s : Fin l → Bool) (is : List (Fin l)) :
    (walkSum a s is).1=(is.map (fun i => if s i then a i else 0)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [walkSum,ih]

theorem walk_cost {l : ℕ} (a : Fin l → ℕ) (s : Fin l → Bool) (is : List (Fin l)) :
    (walkSum a s is).2=4*is.length+1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [walkSum,ih,List.length_cons,Nat.mul_succ]

theorem prefix_sum {l : ℕ} (a : Fin l → ℕ) (s : Fin l → Bool) :
    (walkSum a s (List.finRange l)).1=value a (selected s) := by
  rw [walk_value]
  simp [selected,value,Finset.sum_filter,←List.ofFn_eq_map,List.sum_ofFn]

def appendMask {l k : ℕ} (s : Fin l → Bool) (r : Fin k → Bool) : List (Fin (l+k)) :=
  ((List.finRange l).filter s).map (Fin.castAdd k) ++ ((List.finRange k).filter r).map (Fin.natAdd l)

theorem append_value {l k : ℕ} (s : Fin l → Bool) (r : Fin k → Bool) :
    (appendMask s r).toFinset=joined (selected s) (selected r) := by
  ext j
  simp [appendMask,joined,selected,Finset.mem_map]

def liftWords {l k n : ℕ} (a : Fin l → ℕ) (perm : Fin (l+k) → Fin n) (slot : Option (Fin k))
    (s t : Fin l → Bool) : (List (Fin n) × List (Fin n)) × ℕ :=
  let sx := walkSum a s (List.finRange l)
  let sy := walkSum a t (List.finRange l)
  let empty := fun _ : Fin k => false
  let tails := match slot with
    | none => (empty,empty)
    | some j =>
      if sx.1=sy.1 then (empty,empty)
      else if sx.1<sy.1 then ((fun i => decide (i=j)),fun i => decide (i<j))
      else ((fun i => decide (i<j)),fun i => decide (i=j))
  (((appendMask s tails.1).map perm,(appendMask t tails.2).map perm),sx.2+sy.2+12*(l+k)+10)

def pairSpec {l k : ℕ} (a : Fin l → ℕ) (slot : Option (Fin k)) (s t : Finset (Fin l)) :
    Finset (Fin (l+k)) × Finset (Fin (l+k)) :=
  match slot with
  | none => (joined s ∅,joined t ∅)
  | some j => recover a j s t

private theorem map_spec {N n : ℕ} (f : Fin N ↪ Fin n) (ls : List (Fin N)) :
    (ls.map f).toFinset=ls.toFinset.map f := by ext; simp [Finset.mem_map]

theorem liftWords_value {l k n : ℕ} (a : Fin l → ℕ) (perm : Fin (l+k) ↪ Fin n) (slot : Option (Fin k))
    (s t : Fin l → Bool) :
    let result := liftWords a perm slot s t
    let z := pairSpec a slot (selected s) (selected t)
    result.1.1.toFinset=z.1.map perm ∧ result.1.2.toFinset=z.2.map perm := by
  simp only [liftWords,prefix_sum,map_spec,append_value]
  cases slot with
  | none => simp [pairSpec,selected]
  | some j =>
    have single : selected (fun i => decide (i=j))={j} := by ext; simp [selected]
    have before : selected (fun i => decide (i<j))=Finset.Iio j := by ext; simp [selected]
    simp only [pairSpec,recover]
    split <;> rename_i eq
    · simp [selected]
    · split <;> simp [single,before]

theorem liftWords_cost {l k n : ℕ} (a : Fin l → ℕ) (perm : Fin (l+k) → Fin n) (slot : Option (Fin k))
    (s t : Fin l → Bool) :
    (liftWords a perm slot s t).2 ≤ 20*(l+k)+12 := by
  simp only [liftWords,walk_cost,List.length_finRange]
  omega

/-- Measured masks use direct coordinate reads. Permutations are supplied
as ordinary index tables and applied only while writing the output. -/
structure Implementation {l n : ℕ}
    (mapPair : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n)) where
  run : Equiv.Perm (Fin n) → (Fin l → Bool) → (Fin l → Bool) →
    (List (Fin n) × List (Fin n)) × ℕ
  agrees : ∀ perm s t, let z := mapPair (selected s) (selected t)
    (run perm s t).1.1.toFinset=z.1.map perm.toEmbedding ∧
    (run perm s t).1.2.toFinset=z.2.map perm.toEmbedding
  work : ∀ perm s t, (run perm s t).2 ≤ 20*n+12

def implementation {l k : ℕ} (a : Fin l → ℕ) (slot : Option (Fin k)) :
    Implementation (pairSpec a slot) where
  run perm s t := liftWords a perm slot s t
  agrees perm s t := liftWords_value a perm.toEmbedding slot s t
  work perm s t := liftWords_cost a perm slot s t

def permute {l n : ℕ}
    {f : Finset (Fin l) → Finset (Fin l) → Finset (Fin n) × Finset (Fin n)}
    (g : Implementation f) (orig : Equiv.Perm (Fin n)) :
    Implementation (fun s t => ((f s t).1.map orig.toEmbedding,(f s t).2.map orig.toEmbedding)) where
  run perm := g.run (orig.trans perm)
  agrees perm s t := by
    obtain ⟨a,b⟩ := g.agrees (orig.trans perm) s t
    have eq : (orig.trans perm).toEmbedding=orig.toEmbedding.trans perm.toEmbedding := by ext; rfl
    simpa only [Finset.map_map,eq] using And.intro a b
  work perm s t := g.work (orig.trans perm) s t

end PESS.IntegerSmallLiftWork
