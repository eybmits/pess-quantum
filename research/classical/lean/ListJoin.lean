import BucketStream

/-!
A join taking and returning lists. Eight units per path or match visit
cover the bit list, the read and copied trie nodes, the bucket cell and
the key call, or the emitted pair, append, length scan and filter call.
One additional unit is charged per join even on early termination.
Key and predicate calls each count as one here.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 600000
variable {X Y : Type}

structure ListBatch (X : Type) where
  result : Option (List X)
  steps : ℕ

def joinList (n C : ℕ) (l : ListBatch X) (r : ListBatch Y)
    (key : X → ℤ) (value : Y → ℤ) (test : X × Y → Bool) : ListBatch (X × Y) :=
  match l.result,r.result with
  | some xs,some ys =>
    let z := stream n (C+1) key value xs ys
    ⟨if z.data.length ≤ C then some (z.data.filter test) else none,
      l.steps + r.steps + 8*z.ticks + 1⟩
  | _,_ => ⟨none,l.steps+r.steps+1⟩

noncomputable section
open Classical

def Refines (D : ℕ) (l : ListBatch X) (s : Batch X) : Prop :=
  (∀ a, l.result = some a → a.Nodup) ∧
  l.result.map List.toFinset = s.result ∧
  l.steps + 1 ≤ D * s.visits

theorem stream_spec (n d : ℕ) (key : X → ℤ) (value : Y → ℤ) (xs : List X) (ys : List Y)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hkey : ∀ x, (key x).natAbs < 2^n) (hvalue : ∀ y, (value y).natAbs < 2^n) :
    let out := (stream n d key value xs ys).data
    let B := buckets xs.toFinset ys.toFinset key value
    out.Nodup ∧ out.length = min d B.card ∧ (B.card ≤ d → out.toFinset = B) := by
  have he := scan_data n key value xs ys (fun x _ => hkey x) (fun y _ => hvalue y) d
  have hfull := full_nodup key value hx hy
  have hB : (full key value xs ys).toFinset = buckets xs.toFinset ys.toFinset key value := by
    rw [bucket_pairs]
    ext ⟨x,y⟩
    simp [full,and_assoc]
  have hlen := List.toFinset_card_of_nodup hfull
  rw [hB] at hlen
  dsimp only [stream]
  rw [he,List.length_take, ← hlen]
  exact ⟨hfull.take,rfl,fun h => by rw [List.take_of_length_le (hlen.ge.trans h),hB]⟩

private theorem cost {a b n m x y e D : ℕ} (ha : a+1 ≤ D*x)
    (hb : b+1 ≤ D*y) (hd : 8*(n+2) ≤ D) :
    a + b + 8*(m*(n+2) + e) + 1 + 1 ≤ D*(x+y+m+e) := by
  have h₁ : 8*(m*(n+2)) ≤ D*m := by
    rw [← mul_assoc, mul_right_comm]
    exact Nat.mul_le_mul_right _ hd
  have h₂ : 8*e ≤ D*e := Nat.mul_le_mul_right _ (by omega)
  rw [mul_add,mul_add D,mul_add D,mul_add D]
  omega

theorem join_refines {D n C : ℕ} (hd : 8*(n+2) ≤ D)
    {l : ListBatch X} {r : ListBatch Y} {s : Batch X} {t : Batch Y}
    (hl : Refines D l s) (hr : Refines D r t)
    (key : X → ℤ) (value : Y → ℤ) (test : X × Y → Bool) (keep : X × Y → Prop)
    (hkey : ∀ x, (key x).natAbs < 2^n) (hvalue : ∀ y, (value y).natAbs < 2^n)
    (ht : ∀ a, test a = true ↔ keep a) :
    Refines D (joinList n C l r key value test) (combine C s t key value keep) := by
  obtain ⟨hl,ls,hls⟩ := hl
  obtain ⟨hr,rt,hrt⟩ := hr
  have hab : l.steps+r.steps+1+1 ≤ D*(s.visits+t.visits) := by rw [mul_add]; omega
  unfold Refines joinList combine
  rw [← ls, ← rt]
  cases hx : l.result <;> cases hy : r.result <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, false_implies,
      implies_true, true_and, hab]
  rename_i xs ys
  have xnd := hl xs hx
  have ynd := hr ys hy
  let z := (stream n (C+1) key value xs ys).data
  let B := buckets xs.toFinset ys.toFinset key value
  obtain ⟨hnd,hlen,hfull⟩ := stream_spec n (C+1) key value xs ys xnd ynd hkey hvalue
  have heq : z.length = (inspect C B).length := hlen.trans (inspect_length C B).symm
  refine ⟨?_,?_,?_⟩
  · intro l hh
    split at hh
    · cases Option.some.inj hh
      exact hnd.filter _
    · contradiction
  · by_cases h : B.card ≤ C
    · have h₁ : z.length ≤ C := hlen.trans_le (min_le_of_right_le h)
      have h₂ : (inspect C B).length ≤ C := heq ▸ h₁
      have h₃ : (inspect C B).toFinset = B := by
        have h₄ : B.toList.length ≤ C+1 := by rw [length_toList]; omega
        simp [inspect, List.take_of_length_le h₄]
      rw [ite_eq_left h₁,ite_eq_left h₂, Option.map_some, h₃]
      apply congrArg some
      have h₄ : z.toFinset = B := hfull (h.trans (Nat.le_succ _))
      ext a
      rw [mem_filter,← h₄]
      simp only [List.mem_toFinset, List.mem_filter,ht,z]
    · have h₁ : ¬z.length ≤ C := by change z.length = min (C+1) B.card at hlen; omega
      have h₂ : ¬(inspect C B).length ≤ C := heq ▸ h₁
      rw [ite_eq_right h₁,ite_eq_right h₂]
      rfl
  · rw [stream_ticks,List.toFinset_card_of_nodup xnd,List.toFinset_card_of_nodup ynd,
      ← heq,add_assoc s.visits t.visits, ← add_assoc,add_assoc (s.visits + t.visits)]
    exact cost hls hrt hd

end
end PESS.ClassicalTree.Execution.Index

#print axioms PESS.ClassicalTree.Execution.Index.stream_spec
#print axioms PESS.ClassicalTree.Execution.Index.join_refines
