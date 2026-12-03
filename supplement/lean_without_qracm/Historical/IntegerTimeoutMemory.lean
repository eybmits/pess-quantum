import Historical.IntegerStorageSchedule
import Historical.IntegerDenseSetup
import Historical.IntegerRankTickets
import Historical.IntegerTicketArray

/-! Before a dense tag has returned, reserve sieve scratch and both ordered
prime arrays for every tag, and the in-progress list, reversal, and indexed
array for each bounded vector. These allowances also apply on a timeout. -/
namespace PESS.IntegerPhaseMemory
open IntegerRunResources IntegerDenseRun IntegerHeadlineBudget IntegerDenseFairRun IntegerFairProgram
open IntegerStructure
open scoped BigOperators
noncomputable section
open Classical
set_option exponentiation.threshold 1024

def primeStorage (R : ℕ) := sieveWords R.size+(IntegerPrimeRanks.prepare R).1.size

theorem prime_storage_bound (R : ℕ) : primeStorage R ≤ 2*(IntegerPrimeRanks.prepare R).2 := by
  have h := sieve_work_space R.size
  change sieveWords R.size+((PrimeHashCost.sieveWithCost R.size).1.toArray).size ≤
    2*((PrimeHashCost.sieveWithCost R.size).2+(PrimeHashCost.sieveWithCost R.size).1.length+1)
  rw [List.size_toArray]; omega

def primeSlots (n : ℕ) (ws : List ℕ) :=
  ∑ i : Tag n ws, (primeStorage (i.val.choose (radius i.val))+
    primeStorage (ConcreteDictionary.otherScale i.val (radius i.val))+2)

theorem prime_slots_bound (n : ℕ) (ws : List ℕ) (len : ws.length≤maxLen n) :
    primeSlots n ws ≤ 2*IntegerDenseSetup.factor n*2^budgetBits n := by
  have per (i : Tag n ws) : primeStorage (i.val.choose (radius i.val))+
    primeStorage (ConcreteDictionary.otherScale i.val (radius i.val))+2 ≤ 2*IntegerDenseSetup.term i.val := by
    have h₁ := prime_storage_bound (i.val.choose (radius i.val))
    have h₂ := prime_storage_bound (ConcreteDictionary.otherScale i.val (radius i.val))
    dsimp only [IntegerDenseSetup.term]; omega
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _=>per i
  rw [←Finset.mul_sum] at a
  change primeSlots n ws ≤ 2*IntegerDenseSetup.reserve n ws at a
  exact a.trans ((Nat.mul_le_mul_left _ (IntegerDenseSetup.bound n ws len)).trans_eq (by ring))

/-- Per complete key, include both physical attempts, every pre-draw array
and all incomplete label/address vector prefixes. The fixed-width tickets
can keep both raw bits and the native rejection controller at the same time. -/
def timeoutKey (n : ℕ) (ws : List ℕ) :=
  let p := program n ws
  2*(IntegerRankTickets.extraCap p.1 p.2 + 4*bitCap p.1 p.2)+
    2*repetitions n ws*(primeSlots n ws+4*(slotBudget n ws+1)+8)

def timeoutFactor {R : Type*} [CommSemiring R] (n : R) :=
  let L := maxLen n
  let slot := 2*kLimit n L+4000*wLimit L+4
  16*bitExpression n L L + 2*repeatFactor L*(2*IntegerDenseSetup.factor n+4*slot+8)

theorem timeout_one (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    timeoutKey n ws ≤ timeoutFactor n*2^budgetBits n := by
  let L := maxLen n
  let S := 2^budgetBits n
  let R := repeatFactor L
  let k := kLimit n L
  let W := wLimit L
  let B := bitExpression n L L
  let V := 2*k+4000*W+4
  let p := program n ws
  let D := IntegerDenseSetup.factor n
  have hS : 1≤S := Nat.one_le_pow _ _ (by decide)
  have c := IntegerRankTickets.program_controls p.1 p.2
  have bit : 2*bitCap p.1 p.2≤B*S := (polynomial_bits n ws).trans
    (Nat.mul_le_mul_right _ (coefficient_mono n _ _ _ _ hl hb))
  have k₀ := IntegerHeadlineDense.draw_cap n ws.length ws.sum.size
  change draws n ws ≤ samplesCoeff n ws.length ws.sum.size*S+1 at k₀
  have co : samplesCoeff n ws.length ws.sum.size+1≤k := by
    unfold samplesCoeff k kLimit ConcreteDense.bucketCap ConcreteDense.width tLimit wLimit
    gcongr
  have kc : draws n ws≤k*S := by
    have z := Nat.mul_le_mul_right S co
    nlinarith only [z,k₀,hS]
  have w : ConcreteDense.width ws.length ws.sum.size≤W := by unfold ConcreteDense.width W wLimit; gcongr
  have w' : 4000*ConcreteDense.width ws.length ws.sum.size+4≤(4000*W+4)*S :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4000 w) 4).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4000*W+4) hS)
  have sl : slotBudget n ws+1≤V*S := by dsimp only [slotBudget,V]; nlinarith only [kc,w']
  have primes := prime_slots_bound n ws hl
  change _ ≤ 2*D*S at primes
  have this : primeSlots n ws+4*(slotBudget n ws+1)+8≤(2*D+4*V+8)*S := by
    nlinarith only [primes,sl,hS]
  have arm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (reps_le n ws hl hb)) this
  change 2*(IntegerRankTickets.extraCap p.1 p.2+4*bitCap p.1 p.2)+
    2*repetitions n ws*(primeSlots n ws+4*(slotBudget n ws+1)+8) ≤ (16*B+2*R*(2*D+4*V+8))*S
  change 2*repetitions n ws*(primeSlots n ws+4*(slotBudget n ws+1)+8) ≤ 2*R*((2*D+4*V+8)*S) at arm
  nlinarith only [bit,c,arm]

def timeoutSlots {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  ∑ i : Fin (visibleDenseKeys a hp).length, timeoutKey n ((visibleDenseKeys a hp).get i)

theorem timeout_all {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    timeoutSlots a hp ≤ (n+1)*timeoutFactor n*2^budgetBits n := by
  obtain ⟨cnt,sz⟩ := visible_dimensions a hp
  have per (i : Fin (visibleDenseKeys a hp).length) := timeout_one n _ (sz _ (List.get_mem _ i)).1 (sz _ (List.get_mem _ i)).2
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _=>per i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans ((Nat.mul_le_mul_right _ cnt).trans_eq (Nat.mul_assoc ..).symm)

end
end PESS.IntegerPhaseMemory
