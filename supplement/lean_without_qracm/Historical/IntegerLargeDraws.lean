import Analysis.IntegerVisibleWidths
import Historical.IntegerLargeRun
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The two raw-address tapes for all dense trials of all visited keys.
This count allows every retry to run and every key to be visited. -/
namespace PESS.IntegerLargeDraws
open IntegerStructure IntegerVisibleFamily IntegerVisibleWidths IntegerDenseRun IntegerHeadlineBudget
open IntegerHeadlineDense IntegerHeadlineThreshold ConcreteDense Polynomial

/-- Total length of the two tapes if every retry of every dense key is exhausted. -/
def totalDraws {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ((family a).map fun c =>
    let ws := List.ofFn c.weight
    repetitions n ws * (2*draws n ws)).sum

private def coefficient (n m b : ℕ) :=
  4*80*32000*(width m b)^2*bucketCap m b*(m+1)*(64*(2*n+1)^2)

private theorem coeff_mono (n m b l d : ℕ) (hm : m≤l) (hb : b≤d) :
    coefficient n m b ≤ coefficient n l d := by
  dsimp only [coefficient,bucketCap,width]
  gcongr

private theorem hash_mono (m b l d : ℕ) (hm : m≤l) (hb : b≤d) :
    hashLoss m b ≤ hashLoss l d := by
  dsimp only [hashLoss]
  gcongr

/-- The multiplicative prefactor, expressed over an arbitrary semiring so that
a literal polynomial over the naturals can serve as the bound. -/
def prefactor {R : Type*} [CommSemiring R] (n : R) : R :=
  let m := n+1
  let b := 2*n
  let w := 1000*(1+3*(m+1)*b)
  let buckets := 1+1000*(16*w)*(3*(m+1))*b
  let h := 18*(m+1)^2*b^2
  let K := 4*80*32000*w^2*buckets*(m+1)*(64*(2*n+1)^2)
  let reps := 2*(100*(1+h)*(m+1))
  (n+1)*(reps*(2*(K+1)))

noncomputable def resourcePolynomial : ℕ[X] := prefactor X

theorem resourcePolynomial_eval (n : ℕ) : resourcePolynomial.eval n = prefactor n := by
  simp [resourcePolynomial,prefactor]

private theorem arm_draws (n : ℕ) (ws : List ℕ) (hm : ws.length≤n+1) (hb : ws.sum.size≤2*n) :
    repetitions n ws*(2*draws n ws) ≤
      (2*(100*(1+hashLoss (n+1) (2*n))*((n+1)+1)))*
        (2*(coefficient n (n+1) (2*n)+1))*2^budgetBits n := by
  let S := 2^budgetBits n
  let C := coefficient n (n+1) (2*n)
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have dc : draws n ws ≤ (C+1)*S := by
    apply (draw_cap n ws.length ws.sum.size).trans
    change coefficient n ws.length ws.sum.size*S+1 ≤ _
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right S (coeff_mono n _ _ _ _ hm hb)) hs
  have h₁ := hash_mono _ _ _ _ hm hb
  have h₂ : block n ws.length ≤ n+1 := (min_le_left ..).trans hm
  have rc : repetitions n ws ≤ 2*(100*(1+hashLoss (n+1) (2*n))*((n+1)+1)) := by
    dsimp only [repetitions]
    gcongr
  exact (Nat.mul_le_mul rc (Nat.mul_le_mul_left 2 dc)).trans_eq (by ring)

private theorem sum_bound {A : Type} (ls : List A) (f : A → ℕ) (K : ℕ)
    (bound : ∀ x∈ls, f x ≤ K) : (ls.map f).sum ≤ ls.length*K := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x (by simp)
    have tail := ih fun y hy => bound y (by simp [hy])
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm K]
      using Nat.add_le_add hx tail

theorem total_draws {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n) :
    totalDraws a ≤ resourcePolynomial.eval n * 2^budgetBits n := by
  let K := (2*(100*(1+hashLoss (n+1) (2*n))*((n+1)+1)))*
        (2*(coefficient n (n+1) (2*n)+1))*2^budgetBits n
  have bound (c : Candidate n) (hc : c∈family a) :
      repetitions n (List.ofFn c.weight)*(2*draws n (List.ofFn c.weight)) ≤ K := by
    exact arm_draws _ _ (by simpa using (family_spec a c hc).1) (family_span_bits a promise c hc)
  apply (sum_bound _ _ K bound).trans
  apply (Nat.mul_le_mul_right K (family_length a)).trans
  rw [resourcePolynomial_eval]
  dsimp only [prefactor,K,coefficient,width,bucketCap,hashLoss]
  exact le_of_eq (by ac_rfl)

end PESS.IntegerLargeDraws
