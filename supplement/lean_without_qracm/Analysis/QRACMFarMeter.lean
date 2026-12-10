import Analysis.QRACMFarAdaptive
import Analysis.QRACMFarPolynomial
import Analysis.QRACMFarOriginalCheck

/-! Original-index validation and resource counters for the whole adaptive
far history. Each attempted retry and reached tag dispatch is charged. -/
namespace PESS.QRACMFarMeter

open QRACMFarAdaptive QRACMFarScheduleWork QRACMFarMetadataWork QRACMFarSpaceWork
open QRACMFarRun QRACMFarList IntegerStructure IntegerKey IntegerPermutation
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

local instance (priority := 10) classicalEquality (α : Type) : DecidableEq α := Classical.typeDecidableEq α

variable {n : ℕ} (a : Fin n → ℕ)

/-- The terminal routine checks the two original subsets and their sums.
The charge covers two membership scans, both additions and comparisons. -/
abbrev terminal := QRACMFarOriginalCheck.terminal a

def checkedRun : Law (History a (schedule a) × Option (Answer n)) :=
  mapLaw (QRACMFarAdaptive.run a) (fun x => (x.1,(terminal a x.2).1))

/-- Original validity makes the explicit terminal check preserve the full
outcome law, including failure probability. -/
theorem checked_marginal : mapLaw (checkedRun a) Prod.snd=QRACMFarPhysical.run a := by
  let p := QRACMFarPhysical.run a
  let hist := QRACMFarAdaptive.run a
  have marg : mapLaw hist Prod.snd=p := QRACMFarAdaptive.run_marginal a
  apply law_eq_of_expect
  intro f
  have shift := congrArg (fun q : Law (Option (Answer n)) => q.expect (fun x => f (terminal a x).1)) marg
  change (mapLaw hist Prod.snd).expect (fun x => f (terminal a x).1)=p.expect (fun x => f (terminal a x).1) at shift
  rw [DenseAlgorithmLaw.map_expect] at shift
  simp only [checkedRun,DenseAlgorithmLaw.map_expect]
  change (hist.expect fun x => f (terminal a x.2).1)=p.expect f
  rw [shift]
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro x _
  cases x with
  | none => rfl
  | some xy =>
    by_cases valid : QRACMFarRun.valid a xy
    · have h : xy.1≠xy.2 ∧ value a xy.1=value a xy.2 := valid
      simp [QRACMFarOriginalCheck.terminal_value,h]
    · have h : p.weight (some xy)=0 := QRACMFarPhysical.run_sound a xy valid
      simp [h]

structure Meter where
  work : ℕ
  bits : ℕ
  cells : ℕ

def Meter.follow (first second : Meter) : Meter :=
  ⟨first.work+second.work,max first.bits second.bits,max first.cells second.cells⟩

/-- Each real retry performs a dispatch check and then its counted work.
An empty slot is evidence that the allocated retry was skipped. -/
def retryMeter (t : Tag a) : {N : ℕ} → Tape (Option (Attempt a t)) N → Meter
  | 0,_ => ⟨0,0,0⟩
  | _+1,xs =>
    let tail := retryMeter t xs.2
    match xs.1 with
    | none => tail
    | some x => Meter.follow ⟨QRACMFarScheduleWork.work a x+1,workspace a x,cells a x⟩ tail

/-- Check the result of each reached tag once, and only visit the suffix
recorded by the physical continuation. -/
def historyMeter : {ts : List (Tag a)} → History a ts → Meter
  | [],_ => ⟨1,0,0⟩
  | t::ts,h =>
    let head := retryMeter a t h.1
    let tail := match h.2 with | none => ⟨0,0,0⟩ | some r => historyMeter (ts:=ts) r
    (Meter.follow head tail).follow ⟨1,0,0⟩

def totalMeter (h : History a (schedule a) × Option (Answer n)) : Meter :=
  (historyMeter a h.1).follow ⟨(terminal a h.2).2,0,0⟩

abbrev terminalEnvelope (n : ℕ) := 8*(n+1)^2
abbrev tagEnvelope (n : ℕ) := 30*Pmax n*(trialEnvelope n+1)+1
abbrev adaptiveEnvelope (n : ℕ) := (n+1)*tagEnvelope n+1+terminalEnvelope n

private theorem retry_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) (t : Tag a) {N : ℕ} (history : Tape (Option (Attempt a t)) N) :
    let M := retryMeter a t history
    (M.work:ℝ)≤(N:ℝ)*((trialEnvelope n:ℝ)+1)*2^(11*(n:ℝ)/50) ∧
      M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  induction N with
  | zero =>
    simp only [retryMeter,Nat.cast_zero,zero_mul,le_refl,Nat.zero_le,true_and]
    positivity
  | succ N ih =>
    have tail := ih history.2
    cases stage : history.1 with
    | none =>
      simp only [retryMeter,stage]
      refine ⟨tail.1.trans ?_,tail.2⟩
      gcongr
      norm_num
    | some x =>
      have c := attempt_work a promise far large t x
      have s := attempt_space a promise far large t x
      have bit := max_le s.1 tail.2.1
      have q := max_le s.2 tail.2.2
      simp only [retryMeter,stage,Meter.follow]
      refine ⟨?_,bit,?_⟩
      · rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
        calc
          _ ≤ (trialEnvelope n:ℝ)*E+E+(N:ℝ)*((trialEnvelope n:ℝ)+1)*E := add_le_add (add_le_add c one) tail.1
          _ = _ := by unfold E; push_cast; ring
      · simpa only [Nat.cast_max] using q

private theorem history_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) {ts : List (Tag a)} (history : History a ts) :
    let M := historyMeter a history
    (M.work:ℝ)≤((ts.length:ℝ)*(tagEnvelope n:ℝ)+1)*2^(11*(n:ℝ)/50) ∧
      M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  induction ts with
  | nil =>
    simp only [historyMeter,List.length_nil,Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul,Nat.zero_le,true_and]
    exact ⟨one,by positivity⟩
  | cons t ts ih =>
    let head := retryMeter a t history.1
    let tail : Meter := match history.2 with | none => ⟨0,0,0⟩ | some r => historyMeter a r
    have bound := retry_bound a promise far large t history.1
    have grew : (head.work:ℝ)≤(30*(Pmax n:ℝ))*((trialEnvelope n:ℝ)+1)*E := by
      apply bound.1.trans
      have h : (P a t:ℝ)≤Pmax n := by exact_mod_cast QRACMFarCutoff.overhead_bound a promise t
      push_cast
      gcongr
    have hs : (tail.work:ℝ)≤((ts.length:ℝ)*(tagEnvelope n:ℝ)+1)*E ∧
        tail.bits≤workspaceEnvelope n ∧ (tail.cells:ℝ)≤(cellsEnvelope n:ℝ)*E := by
      cases h : history.2 with
      | none =>
        simp only [tail,h,Nat.cast_zero,Nat.zero_le,true_and]
        constructor <;> positivity
      | some r => simpa only [tail,h] using ih r
    have bit := max_le bound.2.1 hs.2.1
    have q := max_le bound.2.2 hs.2.2
    change (((head.follow tail).follow ⟨1,0,0⟩).work:ℝ)≤_ ∧
      ((head.follow tail).follow ⟨1,0,0⟩).bits≤_ ∧
      (((head.follow tail).follow ⟨1,0,0⟩).cells:ℝ)≤_
    simp only [Meter.follow,Nat.cast_add,Nat.cast_one,Nat.max_zero]
    refine ⟨?_,bit,by simpa only [head,Nat.cast_max,Nat.cast_add] using q⟩
    calc
      _ ≤ (30*(Pmax n:ℝ))*((trialEnvelope n:ℝ)+1)*E+((ts.length:ℝ)*(tagEnvelope n:ℝ)+1)*E+E :=
        add_le_add (add_le_add grew hs.1) one
      _ = _ := by simp only [E,tagEnvelope,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

/-- Every saved full history of the measured scheduler pays for the actual
retries and dispatches and its final original-index validation. -/
theorem total_bound (promise : total a+1<2^n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n))
    (large : 5120≤n) (history : History a (schedule a) × Option (Answer n)) :
    let M := totalMeter a history
    (M.work:ℝ)≤(adaptiveEnvelope n:ℝ)*2^(11*(n:ℝ)/50) ∧
      M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have h := history_bound a promise far large history.1
  have len : ((schedule a).length:ℝ)≤n+1 := by exact_mod_cast schedule_length a
  have terminalCost : (terminal a history.2).2≤terminalEnvelope n :=
    QRACMFarOriginalCheck.terminal_work a history.2
  have te : ((terminal a history.2).2:ℝ)≤(terminalEnvelope n:ℝ)*E := by
    have bound : ((terminal a history.2).2:ℝ)≤terminalEnvelope n := by exact_mod_cast terminalCost
    have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
    exact bound.trans (le_mul_of_one_le_right (by positivity) one)
  change (((historyMeter a history.1).follow ⟨(terminal a history.2).2,0,0⟩).work:ℝ)≤_ ∧
    ((historyMeter a history.1).follow ⟨(terminal a history.2).2,0,0⟩).bits≤_ ∧
    (((historyMeter a history.1).follow ⟨(terminal a history.2).2,0,0⟩).cells:ℝ)≤_
  simp only [Meter.follow,Nat.cast_add,Nat.max_zero]
  refine ⟨?_,h.2.1,by simpa only [Nat.cast_add] using h.2.2⟩
  calc
    _ ≤ (((schedule a).length:ℝ)*(tagEnvelope n:ℝ)+1)*E+(terminalEnvelope n:ℝ)*E := add_le_add h.1 te
    _ ≤ (((n:ℝ)+1)*(tagEnvelope n:ℝ)+1)*E+(terminalEnvelope n:ℝ)*E := by gcongr
    _ = _ := by simp only [E,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

/-- Under the far promise, the checked measured scheduler has the stated
success on original indices, with the same physical ledger as the meter. -/
theorem checked_success (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (2:ℝ)/3≤success (mapLaw (checkedRun a) Prod.snd) := by
  rw [checked_marginal]
  exact QRACMFarScheduleWork.run_success a promise large far

open FiniteAbelianPolynomial QRACMFarPolynomial

theorem terminal_bounded : Bounded terminalEnvelope := bound_of% 8*(variable_bound+1)^2

theorem tag_bounded : Bounded tagEnvelope := bound_of% 30*overhead_parameter*(trial_bounded+1)+1

theorem adaptive_bounded : Bounded adaptiveEnvelope := bound_of% (variable_bound+1)*tag_bounded+1+terminal_bounded

/-- The uniform time and captured-cell factors and the total native
workspace are genuine polynomial bounds in the original input length. -/
theorem resource_envelopes : Bounded adaptiveEnvelope ∧ Bounded workspaceEnvelope ∧ Bounded cellsEnvelope :=
  ⟨adaptive_bounded,workspace_bounded,cells_bounded⟩

/-- On the original far inputs, one checked law gives the success, the
original-index validity, and the bounds on the histories being sampled. -/
theorem original_far (promise : total a+1<2^n) (large : 5120≤n)
    (far : ((2^(4*(n/5)):ℕ):ℤ)≤distance (weights (sorted a) n)) :
    (2:ℝ)/3≤success (mapLaw (checkedRun a) Prod.snd) ∧
    (∀ xy, ¬valid a xy → (mapLaw (checkedRun a) Prod.snd).weight (some xy)=0) ∧
    (∀ history : History a (schedule a) × Option (Answer n),
      let M := totalMeter a history
      (M.work:ℝ)≤(adaptiveEnvelope n:ℝ)*2^(11*(n:ℝ)/50) ∧
        M.bits≤workspaceEnvelope n ∧ (M.cells:ℝ)≤(cellsEnvelope n:ℝ)*2^(11*(n:ℝ)/50)) ∧
    Bounded adaptiveEnvelope ∧ Bounded workspaceEnvelope ∧ Bounded cellsEnvelope := by
  refine ⟨checked_success a promise large far,?_,total_bound a promise far large,resource_envelopes⟩
  rw [checked_marginal]
  exact QRACMFarPhysical.run_sound a

end
end PESS.QRACMFarMeter
