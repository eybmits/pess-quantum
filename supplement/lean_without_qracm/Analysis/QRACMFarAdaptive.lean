import Analysis.QRACMFarScheduleWork

/-! The physical far run with its whole adaptive history. A successful
trial stops both its retry loop and every later tag. -/
namespace PESS.QRACMFarAdaptive

open QRACMFarScheduleWork QRACMFarRun QRACMFarTrialWork QRACMFarList
open QRACMConcreteTrialHistory DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open PESSProof.Dictionary ProbabilisticControl QuantumUniformSolver

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

local instance (priority := 10) classicalEquality (α : Type) : DecidableEq α := Classical.typeDecidableEq α

private theorem map_projection {H K X : Type} [Fintype H] [Fintype K] [Fintype X]
    [DecidableEq K] [DecidableEq X] (p : Law (H × X)) (f : H → K) :
    mapLaw (mapLaw p (fun x => (f x.1,x.2))) Prod.snd=mapLaw p Prod.snd := by
  apply law_eq_of_expect
  intro g
  simp only [DenseAlgorithmLaw.map_expect]

private theorem map_pure {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (x : A) (f : A → B) :
    mapLaw (pureLaw x) f=pureLaw (f x) := by
  apply law_eq_of_expect
  intro g
  simp only [DenseAlgorithmLaw.map_expect,pure_expect]

private def blanks (H : Type) : (N : ℕ) → Tape (Option H) N
  | 0 => ()
  | n+1 => (none,blanks H n)

/-- Keep each reached attempt, leaving the remainder of the public
allocation empty once an attempt has returned a witness. -/
def retryHistory {H X : Type} [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X] (attempt : Law (H × Option X)) :
    (N : ℕ) → Law (Tape (Option H) N × Option X)
  | 0 => pureLaw ((),none)
  | n+1 => mapLaw (thenObserved attempt (retryHistory attempt n))
      (fun p => ((some p.1.1,p.1.2.getD (blanks H n)),p.2))

theorem retry_marginal {H X : Type} [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X] (attempt : Law (H × Option X)) (N : ℕ) :
    mapLaw (retryHistory attempt N) Prod.snd=retryLaw (mapLaw attempt Prod.snd) N := by
  induction N with
  | zero =>
    apply (map_pure ((),(none : Option X)) Prod.snd).trans
    apply law_eq_of_weights
    funext x
    cases x <;> simp [pureLaw,retryLaw,retryWeight]
  | succ n ih =>
    let next := retryHistory attempt n
    let f := fun p : H × Option (Tape (Option H) n) => (some p.1,p.2.getD (blanks H n))
    calc
      _ = mapLaw (thenObserved attempt next) Prod.snd := map_projection _ f
      _ = thenLaw (mapLaw attempt Prod.snd) (mapLaw next Prod.snd) := then_marginal attempt next
      _ = thenLaw (mapLaw attempt Prod.snd) (retryLaw (mapLaw attempt Prod.snd) n) :=
        congrArg (thenLaw (mapLaw attempt Prod.snd)) ih
      _ = _ := by
        apply law_eq_of_weights
        funext x
        cases x <;> rfl

variable {n : ℕ} (a : Fin n → ℕ)

@[instance_reducible] private def attemptFinite (t : Tag a) : Fintype (Attempt a t) := by
  classical
  by_cases test : balancedTest (pivot a t) (d a t)=none
  · let e : QRACMFarHistoryWork.ledger a t test ≃ Attempt a t :=
      { toFun := AttemptChoice.measured test
        invFun := fun h => match h with
          | .short stop => False.elim (stop test)
          | .measured _ r => r
        left_inv := fun _ => rfl
        right_inv := by
          intro h
          cases h with
          | short stop => exact False.elim (stop test)
          | measured _ r => rfl }
    exact Fintype.ofEquiv _ e
  · let e : Unit ≃ Attempt a t :=
      { toFun := fun _ => AttemptChoice.short test
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := by
          intro h
          cases h with
          | short _ => rfl
          | measured go _ => exact False.elim (test go) }
    exact Fintype.ofEquiv Unit e

local instance (t : Tag a) : Fintype (Attempt a t) := attemptFinite a t

def trial (t : Tag a) : Law (Attempt a t × Option (Answer n)) :=
  if h : balancedTest (pivot a t) (d a t)=none then
    mapLaw (QRACMFarHistoryWork.trial a t h) (fun x => (AttemptChoice.measured h x.1,x.2))
  else mapLaw (QRACMFarRun.trial a t) (fun x => (AttemptChoice.short h,x))

theorem trial_marginal (t : Tag a) : mapLaw (trial a t) Prod.snd=QRACMFarRun.trial a t := by
  unfold trial
  split
  · next h =>
    exact (map_projection (QRACMFarHistoryWork.trial a t h) (AttemptChoice.measured h)).trans
      (QRACMFarHistoryWork.trial_marginal a t h)
  · apply law_eq_of_expect
    intro f
    simp only [DenseAlgorithmLaw.map_expect]

abbrev Retries (t : Tag a) := Tape (Option (Attempt a t)) (30*P a t)

def retries (t : Tag a) : Law (Retries a t × Option (Answer n)) := retryHistory (trial a t) (30*P a t)

theorem retries_marginal (t : Tag a) : mapLaw (retries a t) Prod.snd=QRACMFarRun.repeated a t := by
  exact (retry_marginal (trial a t) (30*P a t)).trans
    (congrArg (fun p => retryLaw p (30*P a t)) (trial_marginal a t))

@[reducible] def History : List (Tag a) → Type
  | [] => Unit
  | t::ts => Retries a t × Option (History ts)

instance historyFinite (ts : List (Tag a)) : Fintype (History a ts) := by
  induction ts with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons t ts ih => exact inferInstanceAs (Fintype (Retries a t × Option (History a ts)))

/-- Each continuation is sampled only after the actual failure of the
previous set of retries. Its optional history records that choice. -/
def execute : (ts : List (Tag a)) → Law (History a ts × Option (Answer n))
  | [] => pureLaw ((),none)
  | t::ts => thenObserved (retries a t) (execute ts)

private def dispatch : List (Tag a) → Law (Option (Answer n))
  | [] => failLaw
  | t::ts => thenLaw (QRACMFarRun.repeated a t) (dispatch ts)

private theorem execute_marginal (ts : List (Tag a)) :
    mapLaw (execute a ts) Prod.snd=dispatch a ts := by
  induction ts with
  | nil =>
    apply (map_pure ((),(none : Option (Answer n))) Prod.snd).trans
    apply law_eq_of_weights
    funext x
    cases x <;> simp [dispatch,pureLaw,failLaw]
  | cons t ts ih =>
    exact (then_marginal (retries a t) (execute a ts)).trans
      (congrArg₂ thenLaw (retries_marginal a t) ih)

/-- The measured physical schedule and every ledger it reached. -/
def run : Law (History a (schedule a) × Option (Answer n)) := execute a (schedule a)

theorem run_marginal : mapLaw (run a) Prod.snd=QRACMFarPhysical.run a := by
  rw [run,execute_marginal,QRACMFarPhysical.run_eq,QRACMFarRun.run]
  generalize schedule a=ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold dispatch
    rw [ih]
    rfl

end
end PESS.QRACMFarAdaptive
