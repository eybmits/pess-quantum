import Historical.IntegerMeasuredSchedule
import Historical.IntegerRunResourcesTrace

/-! The post-measurement interpreter reads the actual sampled prime and
labels, recovers a pair, checks it, and records the worst-case work for
that measured target. The native sample and the ordinary table draw have
exactly the mixed finite law used by the probability proof. -/
namespace PESS.IntegerMeasuredJoint
open IntegerMeasuredBudget IntegerMeasuredSchedule IntegerRunResources IntegerHeadlineBudget
open CorrectionAccess PivotAccess SmallSchedule QuantumUniformSolver DenseBin DenseAlgorithmLaw
open PaperBirthday DenseAlgorithmTape DenseAlgorithmRejection ProbabilisticControl
open scoped BigOperators
open Classical
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

variable (ws os : List ℕ) (q : ℕ) [NeZero q]
abbrev d := radius ws.length
abbrev H := History ws q (d ws)

noncomputable def step (h : H ws q) : Option (H ws q) × ℕ :=
  match h.1 with
  | none => (none,1)
  | some r =>
    let tape := h.2
    let p := tape.1.val
    let prime := pr ws (d ws) p tape.1.property
    letI : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
    letI : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
    let w := SmallSchedule.w ws (d ws)
    let out := IntegerMeasuredScan.recover ws os p (d ws) w tape.2
      (correctionCap (d ws) os.length w) ((ws.sum+os.sum)/q) q r.val
    let keep := out.any fun xy => decide (xy.1.1.length = ws.length ∧ xy.1.2.length=os.length ∧
      xy.2.1.length=ws.length ∧ xy.2.2.length=os.length ∧ xy.1≠xy.2 ∧
      residue q (fullKey ws os xy.1)=residue q (fullKey ws os xy.2))
    -- Pay for a second recovery if the output map rereads the successful tag.
    (if keep then some h else none,2*scanOps ws os p w q r.val tape.2+16*(ws.length+os.length+1))

theorem step_value (h : H ws q) :
    (step ws os q h).1 = if SmallSchedule.valid ws os q (d ws) h then some h else none := by
  classical
  obtain ⟨o,z⟩ := h
  cases o with
  | none => simp [step,SmallSchedule.valid,afterSample]
  | some r =>
    simp only [step,IntegerMeasuredScan.recover_eq,SmallSchedule.valid,afterSample]
    simp [Option.any_eq_true,PivotAccess.validPair]

theorem step_work (n : ℕ) (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀x∈ws++os,x<q)
    (h : H ws q) :
    (step ws os q h).2 ≤ (2*factor n+16*(n+1)+1)*2^budgetBits n := by
  have O : 1≤2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  have L' : ws.length+os.length≤n := by simpa using len
  obtain ⟨o,z⟩ := h
  cases o with
  | none =>
    change 1≤_
    exact Nat.succ_le_of_lt (by positivity)
  | some r =>
    have bound := one_bound ws os (NeZero.pos q) fits len split small red z r.val
    let K := factor n
    let S := 2^budgetBits n
    have p : 16*(ws.length+os.length+1) ≤ (16*(n+1)+1)*S := by
      apply (Nat.mul_le_mul_left 16 (Nat.add_le_add_right L' 1)).trans
      exact (Nat.le_succ _).trans (by simpa using Nat.mul_le_mul_left (16*(n+1)+1) O)
    change 2*_+16*(ws.length+os.length+1) ≤ _
    change _ ≤ K*S at bound
    change _ ≤ (2*K+16*(n+1)+1)*S
    nlinarith only [bound,p]

private theorem accept_law {Y : Type} [Fintype Y] [DecidableEq Y] (law : Law Y) (ok : Y → Prop) :
    validatedDraw law ok = mapLaw law (fun h => if ok h then some h else none) := by
  classical
  apply law_eq_of_expect
  intro f
  rw [validated_expect,DenseAlgorithmLaw.map_expect]

noncomputable def armJoint (n B : ℕ) (hd : d ws≤ws.length) (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀x∈ws++os,x<q) :
    Joint (H ws q) (SmallSchedule.arm ws os q (d ws) hd B) (64*((2*factor n+16*(n+1)+1)*2^budgetBits n)) := by
  classical
  letI := ConcretePrimes.nonempty (Nat.choose_pos hd)
  unfold SmallSchedule.arm
  split
  next pos =>
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)) B pos
    let probs := mixedTrial (fun _ : Option (ZMod q) => FirstDraw (P ws (d ws)) (4000*w ws (d ws)))
      E.output (fun _ => firstPrimeLaw (P ws (d ws)) (pr ws (d ws)) (4000*w ws (d ws)))
    refine ⟨Tape (H ws q) 64,tapeFintype _ 64,tapeLaw probs 64,retryRead (step ws os q),?_,
      fun _ => retry_work _ _ (step_work ws os q n fits len split small red) _⟩
    rw [retry_marginal,cappedReject,accept_law]
    congr 2
    funext x
    exact step_value ws os q x
  next =>
    refine ⟨Unit,inferInstance,pureLaw (),fun _ => (none,0),?_,fun _ => Nat.zero_le _⟩
    apply law_eq_of_expect
    intro f
    rw [DenseAlgorithmLaw.map_expect,pure_expect]
    simp [failLaw,Law.expect,Fintype.sum_option]

end PESS.IntegerMeasuredJoint
