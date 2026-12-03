import Historical.IntegerMeasuredFair
import Historical.IntegerPrimeRanks
import Historical.IntegerTicketArray
import Historical.IntegerRankTickets

/-! Actual indexed arrays for the first prime and the resulting label vector.
The ticket charge dominates construction and comparison of every reached
binary word, including a last failed draw. -/
namespace PESS.IntegerMeasuredFairTickets
open IntegerFairProgram IntegerMeasuredFair DenseAlgorithmRejection
noncomputable section

def primeAt (R : ℕ) (i : Fin (ConcretePrimes.pool R).card) : ConcretePrimes.pool R :=
  let v := (IntegerPrimeRanks.prepare R).1[i.val]?.getD 0
  have e : v = (((ConcretePrimes.pool R).orderIsoOfFin rfl) i).val := by simp [v,IntegerPrimeRanks.read]
  ⟨v,e ▸ (((ConcretePrimes.pool R).orderIsoOfFin rfl) i).property⟩

theorem primeAt_eq (R : ℕ) (i : Fin (ConcretePrimes.pool R).card) :
    primeAt R i=((ConcretePrimes.pool R).orderIsoOfFin rfl) i := by
  apply Subtype.ext
  simp [primeAt,IntegerPrimeRanks.read]

def indexed (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (o : Option (ZMod q)) :
    Program (SmallSchedule.History ws q d) (depth ws d) :=
  let R := ws.length.choose d
  .rank (ConcretePrimes.pool R).card
    (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp (ConcretePrimes.nonempty (Nat.choose_pos hd))))
    (fun i =>
      let p := primeAt R i
      IntegerTicketArray.indexed p.val (SmallSchedule.pr ws d p.val p.property).pos
        (labels ws d) (fun v => .ret ⟨o,⟨p,v⟩⟩))

theorem indexed_eq (ws : List ℕ) (q d : ℕ) [NeZero q] (hd : d≤ws.length) (o : Option (ZMod q)) :
    indexed ws q d hd o=labelProgram ws q d hd o := by
  simp only [indexed,labelProgram,prime,IntegerTicketArray.indexed_eq]
  congr 1
  funext i
  let k (p : SmallSchedule.P ws d) : Program (SmallSchedule.History ws q d) (0+labels ws d) :=
    vector p.val (SmallSchedule.pr ws d p.val p.property).pos (labels ws d) (fun v => .ret ⟨o,⟨p,v⟩⟩)
  exact congrArg k (primeAt_eq (ws.length.choose d) i)

/-- Maximum number of word-assembly and rejection-scan operations in
an adaptive ordinary ticket program. -/
def controlCap {A : Type} (calls : ℕ) : {d : ℕ} → Program A d → ℕ
  | _,.ret _ => 0
  | _,.rank m _ next =>
    rejectionCap calls*(5*m.size+2)+(4*rejectionCap calls+1)+
    Finset.univ.sup (fun i => controlCap calls (next i))

theorem control_bound {A : Type} (calls : ℕ) {d : ℕ} (p : Program A d) :
    controlCap calls p≤12*bitCap calls p := by
  induction p with
  | ret a => exact Nat.zero_le _
  | rank m hm next ih =>
    simp only [controlCap,bitCap]
    conv_rhs => rw [Nat.mul_add]
    apply Nat.add_le_add (IntegerRankTickets.controls m calls hm)
    apply Finset.sup_le
    intro i _
    exact (ih i).trans (Nat.mul_le_mul_left 12 (Finset.le_sup (s:=Finset.univ)
      (f:=fun j => bitCap calls (next j)) (Finset.mem_univ i)))

end
end PESS.IntegerMeasuredFairTickets
