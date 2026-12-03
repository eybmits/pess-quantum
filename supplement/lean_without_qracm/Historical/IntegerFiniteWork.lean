import Historical.IntegerFiniteRun
import Historical.IntegerShortJoin
import Historical.IntegerHeadlinePrimary

/-! Time the reference double scan on the bounded base case. Subset masks
are constructed once and each comparison reads at most two length-n words. -/
namespace PESS.IntegerFiniteWork
open PESSProof.Integer IntegerShortWork IntegerHeadlinePrimary IntegerFiniteRun IntegerHeadlineMasks

def domain : ℕ → List (List Bool) × ℕ
  | 0 => ([[]],1)
  | i+1 =>
    let rest := domain i
    let ws := rest.1.map (false :: ·) ++ rest.1.map (true :: ·)
    (ws,rest.2+4*ws.length)

theorem domain_value (n : ℕ) : (domain n).1=masks n := by induction n <;> simp_all [domain,masks]
theorem domain_work (n : ℕ) : (domain n).2 ≤ (4*n+1)*2^n := by
  induction n with
  | zero => simp [domain]
  | succ n ih =>
    have size := masks_length n
    simp only [domain,List.length_append,List.length_map,domain_value,masks_length,pow_succ]
    nlinarith only [ih,Nat.zero_le (n*2^n)]

def check (ws : List ℕ) (x y : List Bool) : Option (List Bool) × ℕ :=
  let u := sumKey ws x
  let v := sumKey ws y
  (if x≠y ∧ u.1=v.1 then some y else none,u.2+v.2+2*x.length+4)

private theorem inner {A : Type} (f : A → Bool) (ls : List A) :
    (ls.findSome? fun x => if f x then some x else none)=ls.find? f := by
  induction ls with
  | nil => rfl
  | cons x ls ih => cases h : f x <;> simp [List.findSome?,List.find?,h,ih]

def batch (ws : List ℕ) (ls : List (List Bool)) (x : List Bool) :=
  let z := first (check ws x) ls
  (z.1.map (fun y => (x,y)),z.2+2)

def run {n : ℕ} (a : Fin n → ℕ) : Option (Pair n) × ℕ :=
  let ws := List.ofFn a
  let xs := domain n
  let z := first (batch ws xs.1) xs.1
  (z.1.map (fun lr => (positions n lr.1,positions n lr.2)),
     z.2+xs.2+4*(n+1)^2+2)

theorem run_value {n : ℕ} (a : Fin n → ℕ) : (run a).1=output a := by
  simp only [run,output,solve,domain_value,first_value,batch,List.length_ofFn]
  congr 1
  apply congrArg (fun f => (masks n).findSome? f)
  funext x
  have h := inner (samePartner (List.ofFn a) x) (masks n)
  simpa only [check,sumKey_value,samePartner,decide_eq_true_eq] using
    congrArg (Option.map fun y => (x,y)) h

theorem run_work {n : ℕ} (a : Fin n → ℕ) (small : n<32) : (run a).2 ≤ 2^75 := by
  let ws := List.ofFn a
  let xs := (domain n).1
  have len : xs.length=2^n := by simp [xs,domain_value,masks_length]
  have cap : 2^n ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have cost (x : List Bool) (hx : x∈xs) : (batch ws xs x).2 ≤ 134*(2^31)+3 := by
    have hx' : x.length=n := (mem_masks_iff n _).mp (domain_value n ▸ hx)
    have each (y : List Bool) : (check ws x y).2≤133 := by
      have h₁ := sumKey_work ws x
      have h₂ := sumKey_work ws y
      change (sumKey ws x).2+(sumKey ws y).2+2*x.length+4 ≤ 133
      simp only [ws,List.length_ofFn] at *; omega
    have H := first_cost (check ws x) xs 133 fun y _ => each y
    change (first (check ws x) xs).2+2 ≤ _
    rw [len] at H
    omega
  have H := first_cost (batch ws xs) xs _ cost
  rw [len] at H
  have hd := domain_work n
  have a₁ := Nat.mul_le_mul (show (4*n+1) ≤ 129 by omega) cap
  have a₂ := Nat.mul_le_mul_left (134*2^31+3+1) cap
  have a₃ := Nat.pow_le_pow_left (show n+1≤32 by omega) 2
  change (first (batch ws xs) xs).2+(domain n).2+4*(n+1)^2+2 ≤ _
  omega

end PESS.IntegerFiniteWork
