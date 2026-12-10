import Analysis.QRACMConcretePhysicalDraw
import Analysis.QRACMFarRun

/-! Lift the measured concrete draw to original integer-list witnesses. -/
namespace PESS.QRACMFarPhysical

open QRACMFarList QRACMFarRun QRACMConcretePhysicalDraw
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver
open IntegerStructure IntegerKey IntegerPermutation

noncomputable section

variable {n : ℕ} (a : Fin n → ℕ)

def trial (t : Tag a) : Law (Option (Answer n)) :=
  let ws := firstBlock a t
  let os := remaining a t
  let d := ws.length/10
  let output := surplusDraw ws os d (Nat.div_le_self _ _) (drawCount a t) (threshold a t)
  mapLaw output (Option.map (fun x => (QRACMFarList.lift a t x.1,QRACMFarList.lift a t x.2)))

theorem trial_eq (t : Tag a) : trial a t=QRACMFarRun.trial a t := by
  simp only [trial,surplusDraw_eq,QRACMFarRun.trial]
  rfl

def repeated (t : Tag a) : Law (Option (Answer n)) := retryLaw (trial a t) (30*P a t)

theorem repeated_eq (t : Tag a) : repeated a t=QRACMFarRun.repeated a t := by
  simp only [repeated,QRACMFarRun.repeated,trial_eq]

private def loop : List (Tag a) → Law (Option (Answer n))
  | [] => failLaw
  | t::ts => thenLaw (repeated a t) (loop ts)

/-- The measured physical trial is retried and visits the original visible
schedule of lifted input lists. -/
def run : Law (Option (Answer n)) := loop a (schedule a)

theorem run_eq : run a=QRACMFarRun.run a := by
  unfold run QRACMFarRun.run
  generalize schedule a=ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change thenLaw (repeated a t) (loop a ts)=_
    rw [repeated_eq,ih]
    rfl

theorem run_sound (xy : Answer n) (invalid : ¬valid a xy) :
    (run a).weight (some xy)=0 := by
  rw [run_eq]
  exact QRACMFarRun.run_sound a xy invalid

theorem run_success (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (cutoff : ∀ t : Tag a, 32*chi a t*zeta n≤2^(n/5)) :
    (2:ℝ)/3≤success (run a) := by
  rw [run_eq]
  exact QRACMFarRun.run_success a promise far cutoff

end
end PESS.QRACMFarPhysical
