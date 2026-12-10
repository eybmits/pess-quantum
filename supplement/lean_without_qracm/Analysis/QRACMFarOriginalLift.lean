import Analysis.QRACMFarPhysical
import Historical.IntegerCandidateRecovery
import Historical.IntegerInputWork
import Analysis.FiniteAbelianPolynomial

/-! Counted lifting of a measured physical mask to its original input
indices, reading the permutation materialized by the input sort. -/
namespace PESS.QRACMFarOriginalLift

open QRACMFarList QRACMConcreteTable IntegerHeadlineStructure IntegerKey IntegerPermutation
open IntegerCandidateWork IntegerInputWork FiniteAbelianPolynomial

set_option maxHeartbeats 1300000

variable {n : ℕ} (a : Fin n → ℕ)

def originalIndex (i : Fin n) : Fin n :=
  (((IntegerInputWork.prepare a).entries[i.val]?).map Prod.snd).getD i

theorem originalIndex_eq : originalIndex a=Tuple.sort a := by
  funext i
  unfold originalIndex
  rw [prepare_entries]
  have hi : i.val<(Array.ofFn (fun j => (a (Tuple.sort a j),Tuple.sort a j))).size := by
    simpa only [Array.size_ofFn] using i.isLt
  simp only [Array.getElem?_eq_getElem hi,Array.getElem_ofFn,Option.map_some,Option.getD_some]

private def bits (t : Tag a) (x : Input (firstBlock a t) (remaining a t))
    (i : Fin (core a t).dimension) : Bool :=
  (inputMask _ _ x)[i.val]!

def recovery (t : Tag a) (x : Input (firstBlock a t) (remaining a t)) : List (Fin n) × ℕ :=
  recover (weights (sorted a) n) (originalIndex a) (visiblePlan a) t.val t.property (bits a t x)

theorem recovery_value (t : Tag a) (x : Input (firstBlock a t) (remaining a t)) :
    (recovery a t x).1.toFinset=QRACMFarList.lift a t x := by
  unfold recovery
  simp only [originalIndex_eq]
  exact (recover_value a (visiblePlan a) t.val t.property (bits a t x)).trans rfl

abbrev liftEnvelope (n : ℕ) :=
  41*(n+1)+4+((n+1)*(2*n+12)+3)+(2*n+3)+(14*n+2)+5*n+4

theorem recovery_work (t : Tag a) (x : Input (firstBlock a t) (remaining a t)) :
    (recovery a t x).2≤liftEnvelope n := by
  exact recover_work ..

theorem lift_bounded : Bounded liftEnvelope := by
  exact bound_of%
    41*(variable_bound+1)+4+((variable_bound+1)*(2*variable_bound+12)+3)+
      (2*variable_bound+3)+(14*variable_bound+2)+5*variable_bound+4

open DenseBin DenseAlgorithmLaw QRACMFarRun

noncomputable section

/-- In the actual measured trial, the counted recovery reads the
materialized permutation and gives the same original-index output. -/
def physicalTrial (t : Tag a) : Law (Option (Answer n)) :=
  let ws := firstBlock a t
  let os := remaining a t
  let d := ws.length/10
  let output := QRACMConcretePhysicalDraw.surplusDraw ws os d (Nat.div_le_self _ _)
    (drawCount a t) (threshold a t)
  mapLaw output (Option.map (fun x => ((recovery a t x.1).1.toFinset,(recovery a t x.2).1.toFinset)))

theorem physicalTrial_eq (t : Tag a) : physicalTrial a t=QRACMFarPhysical.trial a t := by
  unfold physicalTrial QRACMFarPhysical.trial
  simp only [recovery_value]

end
end PESS.QRACMFarOriginalLift
