import Historical.IntegerFairExecutor
import Historical.IntegerDenseFairPolynomial
import Historical.IntegerDenseIndexed

/-! One physical fair-bit execution for the dense procedure. Its histories
record reached ticket tapes and measured ordinary dictionary/terminal work.
A timeout aborts its current complete attempt and preserves all prior costs.
The initial short-relation tests have their own cost certificate. -/
namespace PESS.IntegerDenseFairExecution
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape HybridExecution IntegerFairExecutor
open IntegerFairProgram IntegerDenseRun IntegerDenseFairRun IntegerRunResources
open IntegerHeadlineBudget DenseAlgorithmRejection ProbabilisticControl Polynomial

noncomputable section
open Classical

private theorem pure_agrees {A : Type} [Fintype A] (d e : DecidableEq A) (x : A) :
    @pureLaw A _ d x = @pureLaw A _ e x := by rw [Subsingleton.elim d e]

private theorem map_agrees {A B : Type} [Fintype A] [Fintype B] (d e : DecidableEq B)
    (p : Law A) (f : A → B) : @mapLaw A B _ _ d p f = @mapLaw A B _ _ e p f := by rw [Subsingleton.elim d e]

abbrev rate (n : ℕ) (ws : List ℕ) := rejectionCap (program n ws).1*programWidth n ws
abbrev armCost (n : ℕ) := armFactor n*2^budgetBits n

/-- A terminal receives the exact split and address history produced by the
fair tickets. Its second projection gives the charged ordinary work. -/
abbrev Interpret (n : ℕ) (ws : List ℕ) := (t : Tested n ws) →
  IntegerDenseRun.History n ws t → Option (Pair ws.length) × ℕ

private def terminal (n : ℕ) (ws : List ℕ) (t : Tested n ws) (h : IntegerDenseRun.History n ws t)
    (interpret : Interpret n ws := measuredTrial n ws) :=
  let answer := interpret t h
  ordinary (pureLaw (some answer.1)) answer.2

private def trialRun (n : ℕ) (ws : List ℕ) (t : Tested n ws) (interpret : Interpret n ws := measuredTrial n ws) :=
  after (execute (program n ws).1 (IntegerDenseIndexed.history n ws t)) (fun h => terminal n ws t h interpret)

private theorem trial_output (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    (trialRun n ws t).output=fairLaw (program n ws).1 (tagged n ws t) := by
  rw [trialRun,IntegerDenseIndexed.history_eq,after_output,IntegerFairExecutor.output,tagged,fair_map]
  congr 1
  funext h
  unfold terminal
  rw [ordinary_output,measuredTrial_value]
  exact pure_agrees _ _ _

private theorem trial_only (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    OrdinaryOnly (trialRun n ws t) :=
  after_only _ _ (only (program n ws).1 (IntegerDenseIndexed.history n ws t)) (fun h => ordinary_only (pureLaw (some (measuredTrial n ws t h).1)) _)

private theorem width_eq (n : ℕ) (ws : List ℕ) (e : early n ws=none) :
    programWidth n ws = width n ws (tested_of_empty n ws e) := by
  unfold programWidth
  split
  next _ ne => simp [e] at ne
  next => rfl

private theorem trial_work (n : ℕ) (ws : List ℕ) (e : early n ws=none)
    (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    (trialRun n ws (tested_of_empty n ws e)).WorkBound (((slotBudget n ws+1)*rate n ws+armCost n:ℕ):ℝ) := by
  let t := tested_of_empty n ws e
  unfold trialRun
  rw [IntegerDenseIndexed.history_eq]
  apply after_work (execute (program n ws).1 (rawTagged n ws t)) (terminal n ws t)
  · intro h
    apply (work _ (rawTagged n ws t) h).trans
    have H := bit_bound (program n ws).1 (width n ws t) _ (raw_fits n ws t)
    rw [←width_eq n ws e] at H
    exact Nat.cast_le.mpr H
  · intro h z
    exact (ordinary_work (pureLaw (some (measuredTrial n ws t h).1)) (measuredTrial n ws t h).2 z).trans
      (Nat.cast_le.mpr (measuredTrial_work n ws t h hl hb))

private def rounds (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    ℕ → (interpret : Interpret n ws := measuredTrial n ws) → Execution (Option (Option (Pair ws.length)))
  | 0, _ => ordinary (pureLaw (some none)) 0
  | k+1, interpret => after (trialRun n ws t interpret) (fun o => match o with
    | none => rounds n ws t k interpret
    | some z => execute (program n ws).1 (dummy (some z) (repeatDepth (slotBudget n ws+1) k)))

private theorem rounds_output (n : ℕ) (ws : List ℕ) (t : Tested n ws) (k : ℕ) :
    (rounds n ws t k).output=fairLaw (program n ws).1 (retry (tagged n ws t) k) := by
  induction k with
  | zero =>
    simp only [rounds,ordinary_output,retry,repeatDepth,fairLaw]
    exact pure_agrees _ _ _ 
  | succ k ih =>
    simp only [rounds,after_output,trial_output,retry,repeatDepth,fair_bind]
    congr 1
    funext o
    cases o with
    | none => exact ih
    | some z => exact IntegerFairExecutor.output .. 

private theorem rounds_only (n : ℕ) (ws : List ℕ) (t : Tested n ws) (k : ℕ) :
    OrdinaryOnly (rounds n ws t k) := by
  induction k with
  | zero => exact ordinary_only (pureLaw (some (none : Option (Pair ws.length)))) 0
  | succ k ih =>
    apply after_only (trialRun n ws t) _ (trial_only n ws t)
    intro o
    cases o with
    | none => exact ih
    | some z => exact only _ (dummy (some z) _)

private theorem rounds_work (n : ℕ) (ws : List ℕ) (e : early n ws=none)
    (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) (k : ℕ) :
    (rounds n ws (tested_of_empty n ws e) k).WorkBound
      ((repeatDepth (slotBudget n ws+1) k * rate n ws + k*armCost n : ℕ):ℝ) := by
  let d := slotBudget n ws+1
  let R := rate n ws
  let G := armCost n
  let t := tested_of_empty n ws e
  induction k with
  | zero => intro h; change ((0:ℕ):ℝ) ≤ ((0*R+0*G:ℕ):ℝ); simp
  | succ k ih =>
    have sum : repeatDepth d (k+1)*R+(k+1)*G =
      (d*R+G)+(repeatDepth d k*R+k*G) := by simp only [repeatDepth,add_mul]; ring
    change (rounds n ws t (k+1)).WorkBound ((repeatDepth d (k+1)*R+(k+1)*G:ℕ):ℝ)
    rw [sum]
    apply after_work _ _ _ _ (trial_work n ws e hl hb)
    intro o
    cases o with
    | none => exact ih
    | some z =>
      intro h
      apply (work _ (dummy (some z) _) h).trans
      have W : 1≤programWidth n ws := by rw [width_eq n ws e]; unfold width; omega
      exact_mod_cast (bit_bound (program n ws).1 _ _ (fits_dummy W (some z) (repeatDepth d k))).trans (Nat.le_add_right _ _)

private def once (n : ℕ) (ws : List ℕ) (interpret : Interpret n ws := measuredTrial n ws) :=
  if e : early n ws=none then rounds n ws (tested_of_empty n ws e) (repetitions n ws) interpret
  else execute (program n ws).1 (dummy (early n ws) (program n ws).1)

private theorem once_output (n : ℕ) (ws : List ℕ) :
    (once n ws).output = fairLaw (program n ws).1 (program n ws).2 := by
  by_cases e : early n ws=none
  · simp only [once,program,dite_eq_left e]
    exact rounds_output .. 
  · simp only [once,program,dite_eq_right e]
    exact IntegerFairExecutor.output .. 

private theorem Wpos (n : ℕ) (ws : List ℕ) : 1≤programWidth n ws := by
  unfold programWidth
  split
  next => exact le_rfl
  next => exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)

private theorem once_work (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    (once n ws).WorkBound (((program n ws).1*rate n ws+repetitions n ws*armCost n:ℕ):ℝ) := by
  unfold once
  split
  next e => exact rounds_work n ws e hl hb _
  next =>
    intro h
    apply (work _ _ h).trans
    exact_mod_cast (bit_bound (program n ws).1 _ _ (fits_dummy (Wpos n ws) _ _)).trans (Nat.le_add_right _ _)

/-- Both complete independent attempts use physical fair bits; any failed
prefix charges all earlier dictionary and random-generation operations. -/
private def body (n : ℕ) (ws : List ℕ) (interpret : Interpret n ws := measuredTrial n ws) :
    Execution (Option (Pair ws.length)) :=
  ((once n ws interpret).mapped Option.join).repeated 2

private theorem body_output (n : ℕ) (ws : List ℕ) : (body n ws).output = IntegerDenseFairRun.run n ws := by
  rw [body,Execution.repeated_output,Execution.mapped_output,once_output]
  unfold IntegerDenseFairRun.run flatten
  congr 1
  exact map_agrees _ _ _ _

private def basePolynomial : ℕ[X] :=
  bitExpression X (maxLen X) (maxLen X) + 2*densePolynomial

set_option maxRecDepth 10000 in
private theorem base_eval (n : ℕ) :
    basePolynomial.eval n = bitCoefficient n (maxLen n) (maxLen n) + 2*((n+1)*repeatFactor (maxLen n)*armFactor n) := by
  unfold basePolynomial
  rw [eval_add,eval_mul,eval_ofNat,poly_eval]
  apply congrArg (· + 2*((n+1)*repeatFactor (maxLen n)*armFactor n))
  change (bitExpression X (maxLen X) (maxLen X)).eval n = bitExpression n (maxLen n) (maxLen n)
  simp only [bitExpression,maxLen,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X]

private theorem body_resources (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    (body n ws).WorkBound ((basePolynomial.eval n * 2^budgetBits n:ℕ):ℝ) ∧ OrdinaryOnly (body n ws) := by
  constructor
  · intro h
    have rep := Execution.repeated_workBound ((once n ws).mapped Option.join) 2 _
      (Nat.cast_nonneg _) (once_work n ws hl hb) h
    apply rep.trans
    have reserve := reservation_bound n ws
    have more := coefficient_mono n ws.length ws.sum.size _ _ hl hb
    have rand := reserve.trans (Nat.mul_le_mul_right _ more)
    have measured := Nat.mul_le_mul_right (armCost n) (reps_le n ws hl hb)
    rw [base_eval]
    rw [←Nat.cast_mul]
    apply Nat.cast_le.mpr
    dsimp only [rate,armCost] at *
    rw [add_mul]
    calc
      _ = 2*(program n ws).1*(rejectionCap (program n ws).1*programWidth n ws) +
        2*(repetitions n ws*(armFactor n*2^budgetBits n)) := by ring
      _ ≤ _ := by
        apply Nat.add_le_add rand
        have extra := Nat.le_mul_of_pos_left (repeatFactor (maxLen n)) (Nat.succ_pos n)
        calc
          _ ≤ 2*(repeatFactor (maxLen n)*(armFactor n*2^budgetBits n)) := Nat.mul_le_mul_left 2 measured
          _ ≤ 2*(((n+1)*repeatFactor (maxLen n))*(armFactor n*2^budgetBits n)) := by gcongr
          _ = _ := by ring
  · apply repeated_only
    change OrdinaryOnly (once n ws)
    unfold once
    split
    next e => exact rounds_only n ws (tested_of_empty n ws e) _ 
    next => exact only _ (dummy (early n ws) _)

/-- Worst-case up-front ordinary work for word assembly, rejection tests,
materialization of the three indexed result arrays and preparation of
both sorted prime arrays at every scheduled block. This is reserved before
the first random ticket, even on runs that subsequently time out. -/
def reservation (n : ℕ) (ws : List ℕ) :=
  24*(2*(program n ws).1*rate n ws) + 2*repetitions n ws*IntegerDenseSetup.reserve n ws

theorem controllers_covered (n : ℕ) (ws : List ℕ) :
    let p := program n ws
    2*IntegerRankTickets.extraCap p.1 p.2 + 2*repetitions n ws*(6*(slotBudget n ws+1)) +
        2*repetitions n ws*IntegerDenseSetup.reserve n ws ≤ reservation n ws := by
  apply Nat.add_le_add_right
  have E := IntegerRankTickets.program_controls (program n ws).1 (program n ws).2
  have B := full_bits n ws
  let cap := 2*(program n ws).1*rate n ws
  have words : 2*IntegerRankTickets.extraCap (program n ws).1 (program n ws).2 ≤ 12*cap := by
    calc
      _ ≤ 2*(12*bitCap (program n ws).1 (program n ws).2) := Nat.mul_le_mul_left 2 E
      _ = 12*(2*bitCap (program n ws).1 (program n ws).2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 12 B
  have steps : (program n ws).1 = (slotBudget n ws+1)*repetitions n ws := repeat_count .. 
  have R : 0<rate n ws := Nat.mul_pos (by unfold rejectionCap; omega) (Wpos n ws)
  have l : 2*(program n ws).1 ≤ cap := Nat.le_mul_of_pos_right _ R
  have arrays : 2*repetitions n ws*(6*(slotBudget n ws+1)) ≤ 6*cap := by
    calc
      _ = 6*(2*(program n ws).1) := by rw [steps]; ring
      _ ≤ _ := Nat.mul_le_mul_left 6 l
  change 2*IntegerRankTickets.extraCap (program n ws).1 (program n ws).2 +
      2*repetitions n ws*(6*(slotBudget n ws+1)) ≤ 24*cap
  omega

/-- Run the original capped fair-bit control with the supplied implementation
at every reached ordinary dictionary terminal. -/
def runWith (n : ℕ) (ws : List ℕ) (interpret : Interpret n ws) :=
  (body n ws interpret).prepend [] {classicalOps := reservation n ws}

def run (n : ℕ) (ws : List ℕ) :=
  runWith n ws (measuredTrial n ws)

/-- The state handed to an actual dictionary-and-sort terminal. Ticket
rejection is observed before this state exists. -/
structure ReachedTrial (n : ℕ) (ws : List ℕ) where
  tested : Tested n ws
  history : IntegerDenseRun.History n ws tested

private def reachedTrial (n : ℕ) (ws : List ℕ) (t : Tested n ws)
    (h : (trialRun n ws t).History) : Option (ReachedTrial n ws) :=
  ((execute (program n ws).1 (IntegerDenseIndexed.history n ws t)).flow.result h.1).map
    (fun z => ⟨t,z⟩)

private def reachedRounds (n : ℕ) (ws : List ℕ) (t : Tested n ws) :
    (k : ℕ) → (rounds n ws t k).History → List (ReachedTrial n ws)
  | 0, _ => []
  | k+1, h => by
    change (after (trialRun n ws t) _).History at h
    let first := (reachedTrial n ws t h.1).toList
    if failed : (trialRun n ws t).flow.result h.1 = some none then
      have rest : (rounds n ws t k).History := by
        simpa only [failed, Execution.prepend, DenseAlgorithmExecution.Execution.prepend] using h.2
      exact first ++ reachedRounds n ws t k rest
    else exact first

private def reachedOnce (n : ℕ) (ws : List ℕ) (h : (once n ws).History) : List (ReachedTrial n ws) := by
  by_cases e : early n ws = none
  · have hh : (rounds n ws (tested_of_empty n ws e) (repetitions n ws)).History := by
      simpa only [once, dite_eq_left e] using h
    exact reachedRounds n ws _ _ hh
  · exact []

/-- Dictionary terminals reached on this exact execution history, in
execution order. The short-relation result, ticket timeouts, and stopped
repetitions do not allocate a dictionary terminal. -/
def reachedTrials (n : ℕ) (ws : List ℕ) (h : (run n ws).History) : List (ReachedTrial n ws) := by
  change Tape (once n ws).History 2 at h
  let first := reachedOnce n ws h.1
  exact match ((once n ws).flow.result h.1).join with
    | some _ => first
    | none => first ++ reachedOnce n ws h.2.1

theorem output (n : ℕ) (ws : List ℕ) : (run n ws).output = IntegerDenseFairRun.run n ws := by
  rw [run,runWith,Execution.prepend_output,body_output]

def costPolynomial : ℕ[X] := basePolynomial+24*bitExpression X (maxLen X) (maxLen X)+
  2*repeatFactor (maxLen X)*IntegerDenseSetup.factor X

private theorem bit_eval (n : ℕ) :
    (bitExpression X (maxLen X) (maxLen X)).eval n = bitCoefficient n (maxLen n) (maxLen n) := by
  change _ = bitExpression n (maxLen n) (maxLen n)
  simp only [bitExpression,maxLen,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X]

private theorem setup_eval (n : ℕ) :
    (IntegerDenseSetup.factor X).eval n=IntegerDenseSetup.factor n := by
  simp only [IntegerDenseSetup.factor,maxLen,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X]

private theorem rep_eval (n : ℕ) : (repeatFactor (maxLen X)).eval n=repeatFactor (maxLen n) := by
  simp only [repeatFactor,maxLen,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X]

set_option maxRecDepth 16000 in
private theorem extra_eval (n : ℕ) :
    costPolynomial.eval n = basePolynomial.eval n+24*bitCoefficient n (maxLen n) (maxLen n)+
      2*repeatFactor (maxLen n)*IntegerDenseSetup.factor n := by
  unfold costPolynomial
  simp only [eval_add,eval_mul,eval_ofNat,bit_eval,setup_eval,rep_eval]

theorem resources (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    (run n ws).WorkBound ((costPolynomial.eval n * 2^budgetBits n:ℕ):ℝ) ∧ OrdinaryOnly (run n ws) := by
  obtain ⟨workBody,onlyBody⟩ := body_resources n ws hl hb
  have rand := (reservation_bound n ws).trans (Nat.mul_le_mul_right _ (coefficient_mono n _ _ _ _ hl hb))
  have setup := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (reps_le n ws hl hb)) (IntegerDenseSetup.bound n ws hl)
  constructor
  · intro t
    have bodyNat := Nat.cast_le.mp (workBody t)
    apply Nat.cast_le.mpr
    change (({classicalOps := reservation n ws} : Usage).thenUse ((body n ws).usage t)).work ≤ _
    rw [Usage.work_thenUse]
    change reservation n ws+((body n ws).usage t).work ≤ _
    rw [extra_eval]
    calc
      _ ≤ (24*(bitCoefficient n (maxLen n) (maxLen n)*2^budgetBits n) +
            (2*repeatFactor (maxLen n))*(IntegerDenseSetup.factor n*2^budgetBits n)) +
            basePolynomial.eval n*2^budgetBits n :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 rand) setup) bodyNat
      _ = _ := by ring
  · intro t
    have h := onlyBody t
    change (0+_ =0) ∧ (max 0 _=0) ∧ (0+_=0)
    simpa only [Nat.zero_add,Nat.zero_max] using h

def joint (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n) (hb : ws.sum.size≤maxLen n) :
    Joint (Pair ws.length) (IntegerDenseFairRun.run n ws) (costPolynomial.eval n*2^budgetBits n) :=
  IntegerFairExecutor.joint (run n ws) _ (output n ws) _ (resources n ws hl hb).1

end
end PESS.IntegerDenseFairExecution
