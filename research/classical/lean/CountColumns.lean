import BucketTrie

/-!
For each position i, multiply by c(xᵢ)^100000 where c is the number of
occurrences of its ordered column. This is equivalent to taking one
factor c(y)^(100000*c(y)) for each distinct y. No table of distinct
columns is needed. Reading a digit, making a list cell, comparing
digits and adding an indicator are counted explicitly.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 650000
set_option exponentiation.threshold 200000
variable {t u m n : ℕ}

namespace Filter

abbrev Digits := List (Fin 3)

def gather : (k : ℕ) → Block t u k → Fin (t+u) → Counted Digits
  | 0, x, i => ⟨[Fin.append x.1 x.2 i], 2⟩
  | k+1, x, i =>
    let l := gather k x.1 i
    let r := gather k x.2 i
    ⟨l.data ++ r.data, l.ticks + r.ticks + l.data.length + 1⟩

theorem gather_data (k : ℕ) (x : Block t u k) (i : Fin (t+u)) :
    (gather k x i).data = column k x i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gather, column, ih]

theorem gather_ticks (k : ℕ) (x : Block t u k) (i : Fin (t+u)) (hk : k ≤ 2) :
    (gather k x i).ticks ≤ 16 := by
  match k with
  | 0 | 1 | 2 => simp [gather]
  | _+3 => omega

def equal : Digits → Digits → Counted Bool
  | [], [] => ⟨true,1⟩
  | [], _::_ | _::_, [] => ⟨false,1⟩
  | a::xs, b::ys =>
    let z := equal xs ys
    ⟨decide (a = b) && z.data,z.ticks + 2⟩

theorem equal_data (xs ys : Digits) :
    (equal xs ys).data = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equal]
  | cons a xs ih => cases ys <;> simp [equal,ih]

theorem equal_ticks (xs ys : Digits) :
    (equal xs ys).ticks ≤ 2*xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equal]
  | cons a xs ih =>
    cases ys with
    | nil => simp [equal]
    | cons b ys => simp only [equal, List.length_cons]; have := ih ys; omega

def tally (y : Digits) : {n : ℕ} → (Fin n → Counted Digits) → Counted ℕ
  | 0, _ => ⟨0,0⟩
  | _+1, x =>
    let c := x 0
    let e := equal c.data y
    let z := tally y (fun i => x i.succ)
    ⟨(if e.data then 1 else 0) + z.data,c.ticks + e.ticks + 2 + z.ticks⟩

def freq (x : Fin n → Counted Digits) (y : Digits) := #{i | (x i).data = y}

theorem tally_data (y : Digits) (x : Fin n → Counted Digits) :
    (tally y x).data = freq x y := by
  induction n with
  | zero => simp [tally,freq]
  | succ n ih =>
    have h (y : Digits) (z : Counted Digits) :
        (if (equal z.data y).data then (1:ℕ) else 0) =
        if z.data = y then 1 else 0 := if_congr (equal_data _ _) rfl rfl
    rw [tally]
    simp only [h,ih,freq,card_filter, Fin.sum_univ_succ]

theorem tally_le (y : Digits) (x : Fin n → Counted Digits) :
    (tally y x).data ≤ n := by
  rw [tally_data, freq]
  exact (card_filter_le _ _).trans (by simp)

def small (x : Fin n → Counted Digits) :=
  ∀ i, (x i).ticks ≤ 16 ∧ (x i).data.length ≤ 4

theorem small_gather (k : ℕ) (x : Block t u k) (hk : k ≤ 2) : small (gather k x) := by
  intro i
  refine ⟨gather_ticks _ _ _ hk, ?_⟩
  rw [gather_data, column_length]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hk

theorem tally_ticks (y : Digits) (x : Fin n → Counted Digits) (hx : small x) :
    (tally y x).ticks ≤ 27*n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => hx i.succ)
    obtain ⟨h₁,h₂⟩ := hx 0
    have := equal_ticks (x 0).data y
    simp only [tally]
    omega

theorem per_position (x : Fin n → Counted Digits) :
    (∏ i, freq x (x i).data ^ 100000) =
      ∏ y ∈ univ.image (fun i => (x i).data), freq x y ^ (100000 * freq x y) := by
  let f (i : Fin n) := (x i).data
  rw [← prod_fiberwise_of_maps_to (g := f) (t := univ.image f)
    (fun i hi => mem_image_of_mem _ hi)]
  apply prod_congr rfl
  intro y _
  calc
    _ = ∏ _i ∈ univ.filter (fun i => f i = y), freq x y ^ 100000 := by
      apply prod_congr rfl
      intro i hi
      exact congrArg (fun z => freq x z ^ 100000) (mem_filter.mp hi).2
    _ = _ := by rw [prod_const, ← pow_mul]; rfl

set_option pp.fullNames true
#print axioms gather_data
#print axioms tally_data
#print axioms tally_ticks
#print axioms per_position

end Filter
end PESS.ClassicalTree.Execution.Index
