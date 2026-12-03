import Historical.IntegerWorstCaseRun
import Historical.IntegerLargeDraws
import Historical.IntegerSmallResources

/-! Two address tapes per dense attempt. The same input comparisons and
the same visible keys are used here and in IntegerWorstCaseRun.run. The
bound allows every key to fail and every retry to exhaust both tapes. -/
namespace PESS.IntegerTapeBudget
open IntegerStructure IntegerSmallRun IntegerSmallPlan IntegerDenseRun IntegerLargeDraws
open IntegerHeadlineBudget PaddedDense Polynomial

private def smallDraws {n : ℕ} (a : Fin n → ℕ) (hp : total a+1 < 2^n)
    (hn : 32≤n) (hs : Small a) : ℕ :=
  let p := make a hp (window_ok a hn hs)
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let z := padded xs p.key.q
  2*repetitions n z*draws n z

/-- Maximum number of raw addresses in dense trials on this input. -/
def scheduled {n : ℕ} (a : Fin n → ℕ) (hp : total a+1 < 2^n) : ℕ :=
  if hn : 32≤n then
    if hs : Small a then smallDraws a hp hn hs else totalDraws a
  else 0

private def smallFactor {R : Type*} [CommSemiring R] (n : R) :=
  let m := 2*n+1
  let b := 2*n+3
  let w := 1000*(1+3*(m+1)*b)
  let buckets := 1+1000*(16*w)*(3*(m+1))*b
  let h := 18*(m+1)^2*b^2
  (2*(2*(100*(1+h)*(m+1)))) * (4*80*32000*w^2*buckets*(m+1)*(64*(2*n+1)^2)+1)

noncomputable def polynomial : ℕ[X] := resourcePolynomial + smallFactor X

theorem bounded {n : ℕ} (a : Fin n → ℕ) (hp : total a+1 < 2^n) :
    scheduled a hp ≤ polynomial.eval n * 2^budgetBits n := by
  have eval : polynomial.eval n = resourcePolynomial.eval n + IntegerSmallResources.drawPolynomial n := by
    simp [polynomial,smallFactor,IntegerSmallResources.drawPolynomial,ConcreteDense.width,
      ConcreteDense.bucketCap,ConcreteDense.hashLoss]
  rw [eval]
  unfold scheduled
  split
  next hn =>
    split
    next hs =>
      let p := make a hp (window_ok a hn hs)
      let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
      obtain ⟨hl,hq,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ))
        p.key.positive p.key.fits
      exact (IntegerSmallResources.padded_draws n p.key.q xs (hl.trans p.len) hq red).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    next =>
      exact (total_draws a hp).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  next => exact Nat.zero_le _

end PESS.IntegerTapeBudget
