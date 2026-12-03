import Historical.IntegerDenseSetup
import Historical.IntegerTicketArray

/-! Materialized arrays for the two primes and all three selected-rank
vectors. Every later dictionary and terminal read uses an array index. -/
namespace PESS.IntegerDenseIndexed
open IntegerFairProgram IntegerDenseFairRun IntegerDenseRun IntegerHeadlineBudget
open IntegerHeadlineThreshold ResidueFamily ConcreteDictionary IntegerRunResources
noncomputable section

private def readArray (ps : Finset ℕ) (a : Array ℕ)
    (agrees : ∀ i : Fin ps.card, a[i.val]?=some (((ps.orderIsoOfFin rfl) i).val))
    (i : Fin ps.card) : ps :=
  let v := a[i.val]?.getD 0
  have identical : v = ((ps.orderIsoOfFin rfl) i).val := by simp [v,agrees]
  ⟨v,identical ▸ ((ps.orderIsoOfFin rfl) i).property⟩

private def resizeRank {A : Type} {d s : ℕ} (m : ℕ) (eq : m=s) (pos : 0<s)
    (next : Fin s → Program A d) : Program A (d+1) :=
  .rank m (eq ▸ pos) (fun i => next (Fin.cast eq i))

private theorem resize_eq {A : Type} {d s : ℕ} (m : ℕ) (eq : m=s) (pos : 0<s)
    (next : Fin s → Program A d) : resizeRank m eq pos next = .rank s pos next := by
  subst s
  rfl

/-- A single materialized sieve array provides the cardinality and also
the selected prime. The order isomorphism occurs only in its value proof. -/
def fromPool {A : Type} {d : ℕ} (ps : Finset ℕ) (R : ℕ) (eq : ps=ConcretePrimes.pool R)
    (pos : ps.Nonempty) (next : ps → Program A d) : Program A (d+1) :=
  let a := (IntegerPrimeRanks.prepare R).1
  have count : a.size=ps.card := by
    subst ps
    have h := congrArg List.length (IntegerPrimeRanks.in_order R)
    simpa [a] using h.symm
  have reads (i : Fin ps.card) : a[i.val]?=some (((ps.orderIsoOfFin rfl) i).val) := by
    subst ps
    exact IntegerPrimeRanks.read R i
  resizeRank a.size count (Finset.card_pos.mpr pos) (fun i => next (readArray ps a reads i))

theorem from_pool_eq {A : Type} {d : ℕ} (ps : Finset ℕ) (R : ℕ) (eq : ps=ConcretePrimes.pool R)
    (pos : ps.Nonempty) (next : ps → Program A d) : fromPool ps R eq pos next = prime ps pos next := by
  subst ps
  unfold fromPool prime
  rw [resize_eq]
  congr 1
  funext i
  apply congrArg next
  apply Subtype.ext
  simp [readArray,IntegerPrimeRanks.read]

private def arm {l r : List ℕ} (C : Parameters l r) (k P R : ℕ)
    (pEq : C.P=ConcretePrimes.pool P) (rEq : C.R=ConcretePrimes.pool R)
    {A : Type} (next : IntegerDenseFair.History C k → Program A 0) : Program A (IntegerDenseFair.slots C k) :=
  fromPool C.P P pEq C.nonemptyP fun p =>
    IntegerTicketArray.indexed p.val (C.primeP _ p.property).pos C.labels fun labels =>
      fromPool C.R R rEq C.nonemptyR fun r =>
        .rank C.cap C.capPos fun v =>
          IntegerTicketArray.indexed C.addressSize (NeZero.pos _) k fun l =>
            IntegerTicketArray.indexed C.addressSize (NeZero.pos _) k fun h =>
              next (((⟨p,labels⟩,r),v),(l,h))

def history (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    Program (IntegerDenseRun.History n ws t) (slotBudget n ws+1) :=
  .rank (block n ws.length+1) (Nat.succ_pos _) fun i =>
    let C := params n ws t i
    let h := i.val
    let ps := IntegerDenseSetup.pools n ws t i
    pad (arm C (draws n ws) (h.choose (radius h)) (otherScale h (radius h)) ps.1 ps.2
      fun x => .ret (record n ws t i x)) (slotBudget n ws) (room n ws t i)

theorem history_eq (n : ℕ) (ws : List ℕ) (t : Tested n ws) : history n ws t = rawTagged n ws t := by
  unfold history rawTagged
  congr 1
  funext i
  dsimp only
  simp only [arm,IntegerDenseFair.arm,from_pool_eq,IntegerTicketArray.indexed_eq]

theorem array_coverage (n : ℕ) (ws : List ℕ) (t : Tested n ws) (i : Tag n ws) :
    let C := params n ws t i
    IntegerTicketArray.fields C.labels+2*IntegerTicketArray.fields (draws n ws) ≤ 6*(slotBudget n ws+1) := by
  simp only [IntegerTicketArray.build_work]
  have h := room n ws t i
  dsimp only [IntegerDenseFair.slots,maximum] at h
  omega

end
end PESS.IntegerDenseIndexed
