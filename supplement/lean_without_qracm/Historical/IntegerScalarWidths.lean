import Historical.IntegerDrawCount
import Historical.IntegerRunResourcesSchedule

/-! Polynomial bit lengths for visible scalar arguments used to choose the
dense sample count, including the pre-division numerator and the larger
ceiling-division denominator. -/
namespace PESS.IntegerScalarWidths
open IntegerDenseRun IntegerHeadlineThreshold IntegerHeadlineBudget IntegerRunResources ConcreteDense
open Polynomial

private theorem scaled {x c e : ℕ} (h : x ≤ c*2^e) : x.size≤c+e+1 := by
  have top : x≤2^(c+e) := by
    rw [pow_add]; exact h.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
  exact (Nat.size_le_size top).trans_eq Nat.size_pow

def leading {R : Type*} [CommSemiring R] (u : R) :=
  let w := 1000*(1+3*(u+1)*u)
  let b := 1+1000*(16*w)*(3*(u+1))*u
  20*(32000*w^2*b)*(2*(u+1))

theorem sample_numerator (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hd : ws.sum.size≤maxLen n) :
    (20*(addressLoss ws.length ws.sum.size (radiusCap (block n ws.length))*2^ws.length)*(2*(ws.length+1))).size
      ≤ leading (maxLen n)+2*maxLen n+1 := by
  let m := ws.length
  let d := radiusCap (block n m)
  let L := maxLen n
  have dk : d≤L := (min_le_left ..).trans ((Nat.div_le_self ..).trans ((min_le_left ..).trans hl))
  apply scaled
  change 20*(addressLoss m ws.sum.size d*2^m)*(2*(m+1))≤_
  unfold addressLoss
  calc
    _ = (20*(32000*width m ws.sum.size^2*bucketCap m ws.sum.size)*(2*(m+1)))*2^(d+m) := by rw [pow_add]; ring
    _ ≤ leading L*2^(2*L) := by
      apply Nat.mul_le_mul
      · dsimp only [leading,bucketCap,width]
        have H : m≤L := hl
        have B : ws.sum.size≤L := hd
        gcongr
      · apply Nat.pow_le_pow_right (by decide)
        have H : m≤L := hl
        omega

theorem threshold_denominator (n m : ℕ) :
    (ratioCap n^2*2^block n m).size ≤ (64*(2*n+1)^2)^2+(2*(n+1)+m)+1 := by
  let c := 64*(2*n+1)^2
  let e := (n+1)/2-budgetBits n
  have h : e≤n+1 := (Nat.sub_le ..).trans (Nat.div_le_self ..)
  apply scaled
  change (c*2^e)^2*2^block n m≤_
  calc
    _ = c^2*2^(e*2+block n m) := by rw [mul_pow,pow_add,pow_mul]; ring
    _ ≤ c^2*2^(2*(n+1)+m) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have hm : block n m≤m := min_le_left .. 
      omega

end PESS.IntegerScalarWidths
