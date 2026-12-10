import Analysis.QRACMModularRecoveryWork
import Analysis.QRACMModularScaleLoop
import Analysis.QRACMModularExecution
import Analysis.QRACMHalfTestRate

/-! Composition at the sampler interface. Every attempted guess and every
retry uses the same measured sampler supplied for that guess. The controller
charges preparation of the scale list, preserves it over retries, and reuses
the workspace of successive searches. -/
namespace PESS.QRACMModularController
open DenseBin DenseAlgorithmLaw QuantumUniformSolver HybridExecution ModularBranchLaw
open QRACMExecutionBudget FiniteAbelianPolynomial
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable (ws os : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a∈ws++os,a<q) (small : q<QRACMConcreteTable.Population ws os)
variable (draw : ℕ → Execution (Option (ZMod q)))
local notation "ell" => ws.length+os.length
local notation "scales" => (QRACMModularScaleLoop.make ((ell)+2) 1)
local notation "S" => ((q:ℝ)^((11:ℝ)/40))

def attempt (B : ℕ) :=
  let recovery := (draw B).bind (QRACMModularRunRecovery.dispatch ws os q red small)
  ((QRACMHalfTestExecution.run ws os q).followed recovery).prepend [] {classicalOps:=3,retainedRecords:=1}

def sweep :=
  (NativeCoreExecution.scheduleRun (scales.1.map (attempt ws os q red small draw))).prepend [] {classicalOps:=2}

def solve :=
  let schedule := scales
  (((sweep ws os q red small draw).repeated 880).retain ((ell)+3)).prepend []
    {classicalOps:=schedule.2,retainedRecords:=(ell)+3}

private theorem sameOutput {A : Type} [Fintype A] (e : Execution A) (d d' : DecidableEq A) :
    @Execution.output A _ d e=@Execution.output A _ d' e := by rw [Subsingleton.elim d d']

theorem attempt_output (G : ℕ) (law : (draw G).output=QRACMTotalAttempt.sampler ws os q G) :
    (attempt ws os q red small draw G).output=QRACMTotalAttempt.attempt ws os q G := by
  rw [attempt,Execution.prepend_output,Execution.followed_output,Execution.bind_output,law,
    QRACMTotalAttempt.attempt_eq]
  apply congrArg₂ thenLaw
  · exact (sameOutput _ _ _).trans (QRACMHalfTestExecution.output ws os q)
  unfold QRACMPrepared.sampledRecovery
  apply congrArg (bindLaw _); funext x
  cases x with
  | none => exact Execution.atom_output ..
  | some r => exact QRACMModularRunRecovery.original_output ws os q red small r

theorem solve_output (law : ∀G∈scales.1,(draw G).output=QRACMTotalAttempt.sampler ws os q G) :
    (solve ws os q red small draw).output=QRACMModularExecution.solveHalves ws os q := by
  rw [solve,Execution.prepend_output,Execution.retain_output,Execution.repeated_output,sweep,
    Execution.prepend_output,NativeCoreExecution.scheduleRun_output,List.map_map]
  unfold QRACMModularExecution.solveHalves QRACMModularExecution.sweep QRACMModularExecution.scales
  rw [←(QRACMModularScaleLoop.schedule (ell)).1]
  apply congrArg (fun p=>ProbabilisticControl.retryLaw p 880)
  apply congrArg AlgorithmComposition.schedule
  exact List.map_congr_left (fun g hg=>attempt_output ws os q red small draw g (law g hg))

def attemptTime (sampler : ℕ → ℕ) (n : ℕ) :=
  8*3^20*QRACMHalfTestRate.common n+sampler n+9*QRACMModularRecoveryEnvelope.coeff n+3
def totalTime (sampler : ℕ → ℕ) (n : ℕ) :=
  880*((n+2)*attemptTime sampler n+2)+5*(n+3)+1
def space (qubits : ℕ → ℕ) (n : ℕ) :=
  QRACMHalfTestRate.common n+qubits n+QRACMModularRecoveryEnvelope.bits n

theorem polynomials {t b : ℕ → ℕ} (ht : Bounded t) (hb : Bounded b) : Bounded (totalTime t) ∧ Bounded (space b) := by
  let V := variable_bound
  let H := QRACMHalfTestRate.poly
  let R := QRACMModularRecoveryEnvelope.polynomials.1
  let B := QRACMModularRecoveryEnvelope.polynomials.2
  have K : Bounded (attemptTime t) := bound_of% 8*3^20*H+ht+9*R+3
  exact ⟨bound_of% 880*((V+2)*K+2)+5*(V+3)+1,bound_of% H+hb+B⟩

variable (t b : ℕ → ℕ) (left : ws.length≤os.length) (right : os.length≤ws.length+1)
variable (shortest : 2^(ws.length+os.length)≤2*q)
local notation "Q" => space b (ell)
local notation "T" => ((attemptTime t (ell):ℝ)*S)

include left right shortest in
theorem attempt_fit (G : ℕ) (H : Fits (draw G) ((t (ell):ℝ)*S) (b (ell))) :
    Fits (attempt ws os q red small draw G) T Q := by
  have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have pay : (3:ℝ)≤3*S := by linarith
  have hs : b (ell)≤Q := by unfold space; omega
  have hr : QRACMModularRecoveryEnvelope.bits (ell)≤Q := Nat.le_add_left ..
  have H' := mono H le_rfl hs
  have D (o) := mono (QRACMModularRecoveryWork.dispatch_fit ws os q red small shortest (left.trans (Nat.le_succ _)) right o) le_rfl hr
  have continuation := QRACMExecutionBudget.bind _ H' D (by positivity) (mul_nonneg (by norm_num) (QRACMModularRecoveryEnvelope.currency (ell) q))
  let C := (8*3^20*(QRACMHalfTestRate.common (ell):ℝ))*S
  have F : Fits (QRACMHalfTestExecution.run ws os q) C Q := by
    apply of_path; intro i
    have V := QRACMHalfTestRate.balanced ws os q left right small shortest i
    have m : (4*3^20*(QRACMHalfTestRate.common (ell):ℝ))*S≤C := by dsimp only [C]; gcongr; norm_num
    refine ⟨V.1,V.2.2.trans ?_,V.2.1.trans m⟩; unfold space; omega
  let K := ((t (ell):ℝ)*S)+9*QRACMModularRecoveryEnvelope.rate (ell) q
  have Kpos : 0≤K := add_nonneg (by positivity) (mul_nonneg (by norm_num) (QRACMModularRecoveryEnvelope.currency (ell) q))
  have Cpos : 0≤C := by dsimp only [C]; positivity
  have follow : Fits ((QRACMHalfTestExecution.run ws os q).followed ((draw G).bind _)) (C+K) Q :=
    ⟨Execution.followed_workBound _ _ _ _ Kpos F.1 continuation.1,Execution.followed_space _ _ _ _
      (mono F (le_add_of_nonneg_right Kpos) le_rfl).2 (mono continuation (le_add_of_nonneg_left Cpos) le_rfl).2⟩
  let u : Usage := {classicalOps:=3,retainedRecords:=1}
  have e := QRACMExecutionBudget.prepend follow (add_nonneg Cpos Kpos) u pay (Nat.zero_le Q) ((by norm_num [u] : (u.retainedRecords:ℝ)≤3).trans pay)
  apply mono e _ le_rfl
  unfold attemptTime K C QRACMModularRecoveryEnvelope.rate
  push_cast; ring_nf; rfl

include left right shortest in
theorem solve_fit
    (H : ∀G∈scales.1,Fits (draw G) ((t (ell):ℝ)*S) (b (ell))) :
    Fits (solve ws os q red small draw) ((totalTime t (ell):ℝ)*S) Q := by
  let es := scales.1.map (attempt ws os q red small draw)
  have size : es.length=(ell)+2 := by simp [es,(QRACMModularScaleLoop.schedule (ell)).1,guessSchedule,Nat.log2_two_pow]
  have F (e) (mem : e∈es) : Fits e T Q := by
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp mem
    exact attempt_fit ws os q red small draw t b left right shortest G (H G hG)
  have tpos : 0≤T := by positivity
  have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
  have scale (k : ℕ) : (k:ℝ)≤k*S := by simpa only [mul_one] using mul_le_mul_of_nonneg_left one (Nat.cast_nonneg k)
  let time := ((ell)+2:ℕ)*T
  have L : T≤time := by
    change T≤(((ell)+2:ℕ):ℝ)*T
    exact le_mul_of_one_le_left tpos (by exact_mod_cast (show 1≤(ell)+2 by omega))
  have sch : Fits (NativeCoreExecution.scheduleRun es) time Q := by
    constructor
    · simpa only [size] using NativeCoreExecution.scheduleRun_workBound es T tpos (fun e he=>(F e he).1)
    · exact NativeCoreExecution.scheduleRun_space es _ _ (fun e he=>(mono (F e he) L le_rfl).2)
  let u : Usage := {classicalOps:=2}
  have t0 := tpos.trans L
  have sw := QRACMExecutionBudget.prepend sch t0 u (scale 2) (Nat.zero_le Q) ((by norm_num [u] : (u.retainedRecords:ℝ)≤(2:ℕ)).trans (scale 2))
  let p := (2:ℝ)*S+time
  have pp : 0≤p := add_nonneg (by positivity) t0
  have rep : Fits ((sweep ws os q red small draw).repeated 880) (880*p) Q := by
    refine ⟨Execution.repeated_workBound _ 880 p pp sw.1,Execution.repeated_space _ _ _ _ ?_⟩
    exact (mono sw (show p≤880*p by linarith) le_rfl).2
  let store := (ell)+3
  have buf := QRACMExecutionBudget.retain rep (mul_nonneg (by norm_num) pp) store (scale store)
  let head : Usage := {classicalOps:=scales.2,retainedRecords:=store}
  have count := (QRACMModularScaleLoop.schedule (ell)).2
  have header : (head.work:ℝ)≤(4*((ell)+2)+1:ℕ)*S := by change (scales.2:ℝ)≤_; rw [count]; exact scale _
  have mem : (store:ℝ)≤(4*((ell)+2)+1:ℕ)*S := (by exact_mod_cast (show store≤4*((ell)+2)+1 by dsimp [store]; omega) : (store:ℝ)≤(4*((ell)+2)+1:ℕ)).trans (scale _)
  have fin := QRACMExecutionBudget.prepend buf (by dsimp only [store]; positivity) head header (Nat.zero_le Q) mem
  apply mono fin _ le_rfl
  dsimp only [store,p,time,totalTime]; push_cast; nlinarith only [one]

end
end PESS.QRACMModularController
