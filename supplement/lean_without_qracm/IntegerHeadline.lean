import Historical.IntegerHeadlineOriginal
import Historical.IntegerHeadlinePadding
import Historical.IntegerHeadlineSampler
import Historical.IntegerHeadlineLifts
import Historical.IntegerHeadlinePrimary
import PESS.PrimeHashCost

/-! Entry point for the checked components of the integer PESS algorithm
with the sharpened ordinary-memory budget used by IntegerWorstCase.end_to_end. -/

namespace PESS.IntegerHeadline
open IntegerHeadlineBudget IntegerHeadlineLifts IntegerHeadlineRecovery PivotAccess

/-- The exact number of scanned address triples for a measured residue,
on the visible prefix chosen in the small-distance reduction. The result
also bounds unsuccessful lookups and holds for every classical table. -/
theorem ordinary_recovery_cap {p z : ℕ} [NeZero z] (table : Family p z)
    (n q r w : ℕ) (hq : 0 < q) (ws os : List ℕ)
    (split : ws.length = min (ws.length + os.length) (2*budgetBits n))
    (size : (2^(ws.length + os.length))^2 < 256*2^n*(2^budgetBits n)^2) :
    let us := reduce q ws
    let vs := reduce q os
    let ts := lifts q r ((us.sum+vs.sum)/q)
    let t := 4000*w
    let cap := correctionCap (radius ws.length) os.length w
    let reads := ts.length*(t*cap)
    reads ≤ (ws.length+os.length+1)*(2048000*w^2)*2^budgetBits n ∧
      (scan (candidates table us vs t cap ts)).2 ≤ reads := by
  let m := ws.length + os.length
  let k := budgetBits n
  have exponent : 2*m < 8+n+2*k := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1
    simpa only [Nat.mul_comm 2 m, Nat.mul_comm 2 k, pow_add,pow_mul,
      show (2:ℕ)^8=256 by decide,m,k] using size
  have within : ws.length ≤ 2*k := split.trans_le (Nat.min_le_right _ _)
  have correction := radius_cap_exponent n ws.length within
  have radius_le := radius_le_cap ws.length ws.length (Nat.le_refl _)
  have bits : radius ws.length + os.length ≤ k+6 := by
    change radiusCap ws.length + ((n+1)/2 - k) ≤ k+2 at correction
    change ws.length = min (ws.length + os.length) (2*k) at split
    dsimp [m] at exponent
    omega
  have dyadic : 2^(radius ws.length)*2^os.length ≤ 64*2^k := by
    rw [←pow_add,show 64=2^6 by decide,←pow_add,Nat.add_comm 6 k]
    exact Nat.pow_le_pow_right (by decide) bits
  have len := lift_count q r hq ws os
  constructor
  · apply (Nat.mul_le_mul_right _ len).trans
    dsimp only [correctionCap]
    change _ ≤ _ * _ * 2^k
    rw [Nat.mul_assoc (ws.length+os.length+1) (2048000*w^2) (2^k)]
    apply Nat.mul_le_mul_left
    calc
      _ = (32000*w^2)*(2^(radius ws.length)*2^os.length) := by ring
      _ ≤ (32000*w^2)*(64*2^k) := Nat.mul_le_mul_left _ dyadic
      _ = _ := by ring
  · have spec := measured_lifts table (reduce q ws) (reduce q os) (4000*w)
      (correctionCap (radius ws.length) os.length w)
      (((reduce q ws).sum+(reduce q os).sum)/q) q r
    simpa only [lifts,List.length_map,List.length_range] using spec.2

private theorem sieve_arithmetic (h T : ℕ) :
    20*(h+1)*(2*T)+5*(2*T+1) = (40*(h+1)+10)*T+5 := by ring

/-- The two sieves actually used for a dense table, and the maximum number
of pivot records per label, at the headline radius. The dyadic padding of
each prime interval is charged even if the resulting table is unsuccessful. -/
theorem prime_setup (n h w : ℕ) (within : h ≤ 2*budgetBits n) :
    let d := radius h
    let R := h.choose d
    let B := ConcreteDictionary.otherScale h d
    let S := 2^(budgetBits n)
    let T := 2^810*(h+1)^2*S
    pivotCap h d w ≤ 16*w*T ∧
      ∀ U, U=R ∨ U=B →
        (PrimeHashCost.sieveWithCost U.size).1 = PrimeHashSieve.sievedPrimes U.size ∧
        (PrimeHashCost.sieveWithCost U.size).2 ≤ (40*(h+1)+10)*T+5 := by
  let d := radius h
  let R := h.choose d
  let B := ConcreteDictionary.otherScale h d
  let S := 2^budgetBits n
  let T := 2^810*(h+1)^2*S
  have hd : d≤h := by have := (radius_bounds h).1; dsimp [d]; omega
  have hr : 0<R := Nat.choose_pos hd
  have rpop : R≤2^h := Nat.choose_le_two_pow ..
  have bpop : B≤2^h := Nat.div_le_self ..
  have bp : 0<B := Nat.div_pos rpop hr
  obtain ⟨rupper,low⟩ := pivot_table_bounds h
  have sceil : 2^((h+1)/2) ≤ S := Nat.pow_le_pow_right (by decide) (by omega)
  have rsmall : R≤S := rupper.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have st : S≤T := Nat.le_mul_of_pos_left _ (by positivity)
  have bsmall : B≤T := by
    apply Nat.div_le_of_le_mul
    change 2^h ≤ R*T
    rw [Nat.mul_comm R T]
    exact low.trans (Nat.mul_le_mul_right R (Nat.mul_le_mul_left _ sceil))
  refine ⟨(ConcreteDictionary.pivot_bound hd w).trans (Nat.mul_le_mul_left _ bsmall),?_⟩
  intro U hU
  have bounds : 0<U ∧ U≤T ∧ U≤2^h := by
    rcases hU with rfl|rfl
    · exact ⟨hr,rsmall.trans st,rpop⟩
    · exact ⟨bp,bsmall,bpop⟩
  have bit : U.size≤h+1 := by simpa only [Nat.size_pow] using Nat.size_le_size bounds.2.2
  have cap := (ConcretePrimes.ceiling bounds.1).trans (Nat.mul_le_mul_left 2 bounds.2.1)
  refine ⟨PrimeHashCost.sieve_output _,(PrimeHashCost.sieve_work _).trans ?_⟩
  calc
    _ ≤ 20*(h+1)*(2*T)+5*(2*T+1) := by gcongr
    _ = _ := sieve_arithmetic h T

end PESS.IntegerHeadline
