import Historical.IntegerDenseFairPolynomial
import Historical.IntegerRunResourcesSchedule
import Historical.IntegerPrimeRanks

/-! Eager bounded arrays for all first/second prime choices. Both arrays
can be prepared before drawing any tag, including on a timeout. -/
namespace PESS.IntegerDenseSetup
open IntegerDenseFairRun IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerRunResources ConcreteDictionary PrimeHashCost
set_option exponentiation.threshold 1024

/-- Two sizes and two indexed prime reads accompany the counted sieves. -/
def term (h : ℕ) :=
  (IntegerPrimeRanks.prepare (h.choose (radius h))).2+
  (IntegerPrimeRanks.prepare (otherScale h (radius h))).2+4

def reserve (n : ℕ) (ws : List ℕ) :=
  ∑ i : Tag n ws,term i.val

def factor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  (L+1)*(4*((40*(L+1)+10)*(2^810*(L+1)^2)+5)+4)

/-- The two arrays charged for tag i are precisely the ordered prime
pools used to turn the physical sampled ranks into primes in that history. -/
theorem pools (n : ℕ) (ws : List ℕ) (t : IntegerDenseRun.Tested n ws) (i : Tag n ws) :
    let C := params n ws t i
    C.P=ConcretePrimes.pool (i.val.choose (radius i.val)) ∧
      C.R=ConcretePrimes.pool (otherScale i.val (radius i.val)) := by
  have hi : i.val≤ws.length := (Nat.le_of_lt_succ i.isLt).trans (min_le_left ..)
  have he : (ws.take i.val).length=i.val := by simp [List.length_take,min_eq_left hi]
  change ConcretePrimes.pool ((ws.take i.val).length.choose (radius i.val)) = _ ∧
    ConcretePrimes.pool (otherScale (ws.take i.val).length (radius i.val)) = _
  simp [he]

theorem bound (n : ℕ) (ws : List ℕ) (hl : ws.length ≤ maxLen n) :
    reserve n ws ≤ factor n*2^budgetBits n := by
  let L := maxLen n
  let S := 2^budgetBits n
  let fac := (40*(L+1)+10)*(2^810*(L+1)^2)+5
  have hs : 1≤S := Nat.one_le_pow _ _ (by decide)
  have each (i : Tag n ws) : term i.val ≤ (4*fac+4)*S := by
    let h := i.val
    have di : h≤block n ws.length := Nat.le_of_lt_succ i.isLt
    have lim : h≤L := di.trans ((min_le_left _ _).trans hl)
    have within : h≤2*budgetBits n := di.trans (min_le_right ..)
    have known := (IntegerHeadline.prime_setup n h 0 within).2
    have one (U : ℕ) (ok : U=h.choose (radius h) ∨ U=otherScale h (radius h)) :
        (IntegerPrimeRanks.prepare U).2 ≤ 2*(fac*S) := by
      apply (IntegerPrimeRanks.within_sieve U).trans
      apply Nat.mul_le_mul_left
      apply (known U ok).2.trans
      calc
        _ ≤ (40*(L+1)+10)*(2^810*(L+1)^2*S)+5 := by gcongr
        _ ≤ _ := by
          have g := Nat.mul_le_mul_left 5 hs
          dsimp only [fac]
          nlinarith only [g]
    have a := one _ (Or.inl rfl)
    have b := one _ (Or.inr rfl)
    change _+_+4≤_
    nlinarith only [a,b,hs]
  have T := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Tag n ws => (4*fac+4)*S) (fun i _ => each i)
  have tag : block n ws.length+1≤L+1 := Nat.add_le_add_right ((min_le_left _ _).trans hl) 1
  apply T.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (Nat.mul_le_mul_right _ tag).trans_eq
  simp only [factor,fac,L,S,Nat.mul_assoc]

end PESS.IntegerDenseSetup
