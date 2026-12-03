import Historical.IntegerFairProgram
import Historical.ConcretePrimes
import PESS.PrimeHashCost

/-! The order isomorphism used in a fair prime draw is a single classical
array read from the increasing list produced by the counted sieve. -/
namespace PESS.IntegerPrimeRanks
open PrimeHashSieve PrimeHashCost ConcretePrimes

def prepare (R : ℕ) : Array ℕ × ℕ :=
  let z := sieveWithCost R.size
  (z.1.toArray,z.2+z.1.length+1)

private theorem ascending (k : ℕ) : (sievedPrimes k).SortedLT := by
  apply List.Pairwise.sortedLT
  unfold sievedPrimes
  rw [List.pairwise_map]
  exact (List.sortedLT_finRange _).pairwise.filter _

theorem in_order (R : ℕ) : (pool R).sort (· ≤ ·) = (prepare R).1.toList := by
  rw [show (prepare R).1.toList=sievedPrimes R.size by simp [prepare,sieve_output]]
  apply (pool R).sortedLT_sort.eq_of_mem_iff (ascending _)
  intro x
  simp [ConcretePrimes.mem,mem_sievedPrimes]

theorem read (R : ℕ) (i : Fin (pool R).card) :
    (prepare R).1[i.val]? = some (((pool R).orderIsoOfFin rfl i).val) := by
  calc
    _ = ((pool R).sort (· ≤ ·))[i.val]? := by rw [in_order]; simp
    _ = _ := by rw [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply]; exact List.getElem?_eq_getElem _

theorem setup (R : ℕ) : (prepare R).2=(sieveWithCost R.size).2+(pool R).card+1 := by
  simp only [prepare,sieve_output]
  rfl

theorem setup_bound (R : ℕ) : (prepare R).2 ≤ 20*R.size*2^R.size+6*(2^R.size+1)+1 := by
  rw [setup]
  have c : (pool R).card≤2^R.size+1 := by
    have incl : pool R ⊆ Finset.range (2^R.size+1) := by
      intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (((ConcretePrimes.mem R x).1 hx).1))
    simpa using Finset.card_le_card incl
  have w := sieve_work R.size
  omega

theorem within_sieve (R : ℕ) : (prepare R).2 ≤ 2*(sieveWithCost R.size).2 := by
  rw [setup]
  have incl : pool R ⊆ Finset.range (2^R.size+1) := by
    intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (((ConcretePrimes.mem R x).1 hx).1))
  have c : (pool R).card ≤ 2^R.size+1 := by simpa using Finset.card_le_card incl
  have floor : 3*(2^R.size+1) ≤ (sieveWithCost R.size).2 := Nat.le_add_left ..
  have pos : 0 < (2:ℕ)^R.size := by positivity
  omega

end PESS.IntegerPrimeRanks
