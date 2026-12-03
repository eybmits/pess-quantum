import Historical.IntegerRunResourcesSchedule

/-! The finite dense-trial tapes drive both the original output distribution
and the ordinary dictionary/terminal operation counter. Unused retries are
discarded when a checked pair is returned. -/
namespace PESS.IntegerRunResources
open DenseBin DenseAlgorithmLaw DenseAlgorithmRejection DenseAlgorithmTape
open ProbabilisticControl IntegerDenseRun IntegerHeadlineBudget IntegerHeadlineDense
open IntegerHeadlineThreshold IntegerHeadlineBatches ConcreteDense ResidueFamily PivotAccess

def retryRead {H Y : Type} (step : H → Option Y × ℕ) :
    {r : ℕ} → Tape H r → Option Y × ℕ
  | 0,_ => (none,0)
  | _+1,(h,tail) =>
    let now := step h
    match now.1 with
    | some z => (some z,now.2)
    | none =>
      let next := retryRead step tail
      (next.1,now.2+next.2)

theorem retry_work {H Y : Type} (step : H → Option Y × ℕ) (K : ℕ)
    (each : ∀ h, (step h).2≤K) {r : ℕ} (t : Tape H r) :
    (retryRead step t).2 ≤ r*K := by
  induction r with
  | zero => simp [retryRead]
  | succ r ih =>
    obtain ⟨h,t⟩ := t
    have a := each h
    have b := ih t
    simp only [retryRead,Nat.succ_mul]
    split <;> dsimp only <;> omega

theorem retry_marginal {H Y : Type} [Fintype H] [Fintype Y] [DecidableEq H]
    [DecidableEq Y] (p : Law H) (step : H → Option Y × ℕ) (r : ℕ) :
    mapLaw (tapeLaw p r) (fun t => (retryRead step t).1) =
      retryLaw (mapLaw p (fun h => (step h).1)) r := by
  induction r with
  | zero =>
    apply law_eq_of_expect
    intro f
    rw [DenseAlgorithmLaw.map_expect]
    simp [tapeLaw,retryRead,pureLaw,retryLaw,retryWeight,Law.expect,Fintype.sum_option]
  | succ r ih =>
    apply law_eq_of_expect
    intro f
    rw [DenseAlgorithmLaw.map_expect,tape_expect_succ,retry_expect_succ,DenseAlgorithmLaw.map_expect]
    congr 1
    funext h
    cases he : (step h).1 with
    | some y => simp [retryRead,he,Law.expect_const]
    | none =>
      simp only [retryRead,he]
      rw [← DenseAlgorithmLaw.map_expect,ih]


/-- The eager arrays and transition list shared by the early scan and by every
read of the selected table. The literal masks returned by the ordinary
decoder feed the stable sort and final check directly. -/
def ordinaryFinish {ws os : List ℕ} (whole : List ℕ) (C : Parameters ws os)
    {k : ℕ} (e : C.flatPlan.History k) : Option (IntegerDenseRun.Pair whole.length) × ℕ :=
  let z : C.Settings := e.1.1
  let v : Fin C.cap := e.1.2
  letI := C.modulusNe z.1
  letI := C.emptyNe z.1
  let p := z.1.1.val
  let steps := CountingDigits.boxSteps (CorrectionAccess.digits ws os p)
  let tab := IntegerRunResources.build ws os p z.2.val C.d C.w z.1.2
  let earlyPair := ((IntegerRunResources.early tab).map (liftEarly os)).map
    (fun ab => (ResidueFamily.merge ab.1,ResidueFamily.merge ab.2))
  let read (a : Fin C.addressSize) :=
    let pos := C.coordinates.symm a
    (tab.rows[pos.1.1.val]?.bind fun row =>
      (readWithCost ws os row.2 (tab.correction ((v.val:ℤ)-row.1.val)) steps
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (p*z.2.val) v.val).1).map ResidueFamily.merge
  next (match earlyPair with
    | some xy => (some xy,1)
    | none => terminal whole (PaperBirthday.decodedTapes read e.2)) (finalCheck whole)

theorem ordinaryFinish_eq {ws os : List ℕ} (whole : List ℕ) (C : Parameters ws os)
    {k : ℕ} (e : C.flatPlan.History k) :
    ordinaryFinish whole C e = finishChecked whole C.flatPlan k e := by
  let z : C.Settings := e.1.1
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  let tab := IntegerRunResources.build ws os z.1.1.val z.2.val C.d C.w z.1.2
  let v : Fin C.cap := e.1.2
  let read (a : Fin C.addressSize) :=
    let pos := C.coordinates.symm a
    (tab.rows[pos.1.1.val]?.bind fun row =>
      (readWithCost ws os row.2 (tab.correction ((v.val:ℤ)-row.1.val))
        (CountingDigits.boxSteps (CorrectionAccess.digits ws os z.1.1.val))
        C.corrections pos.1.2.val z.2.val C.T pos.2.val (z.1.1.val*z.2.val) v.val).1).map ResidueFamily.merge
  have reads : read=C.flatPlan.decode e.1.1 e.1.2 := by
    funext a
    change _ = (C.decode z v a).map ResidueFamily.merge
    rw [← measured_eq C z v a]
    simp only [read,measured]
    rw [show IntegerRunResources.build ws os z.1.1.val z.2.val C.d C.w z.1.2=tab from rfl]
    cases tab.rows[(C.coordinates.symm a).1.1.val]? <;> rfl
  have early : ((IntegerRunResources.early tab).map (liftEarly os)).map
      (fun ab => (ResidueFamily.merge ab.1,ResidueFamily.merge ab.2)) = C.flatPlan.early e.1.1 := by
    change _ = ((PivotAccess.early (PivotAccess.build ws os z.1.1.val C.d C.w z.1.2)).map _).map _
    rw [show IntegerRunResources.early tab = _ from IntegerRunResources.early_eq ws os z.1.1.val z.2.val C.d C.w z.1.2]
  unfold finishChecked fullFinish
  change next (match _ with
    | some xy => (some xy,1)
    | none => terminal whole (PaperBirthday.decodedTapes read e.2)) _ = _
  rw [early,reads]
  cases C.flatPlan.early e.1.1 <;> rfl

private theorem trial_bound {n : ℕ} {weight ws os : List ℕ} (join : ws++os=weight)
    (d : ℕ) (dr : d=radius ws.length) (hd : d≤ws.length) (ok : PESSProof.Dictionary.balancedTest ws d=none)
    (within : ws.length ≤ 2*budgetBits n) (hl : weight.length ≤ maxLen n) (hb : weight.sum.size ≤ maxLen n)
    (e : (ConcreteDictionary.make ws os _ hd ok).flatPlan.History (draws n weight)) :
    let C := ConcreteDictionary.make ws os _ hd ok
    dictionaryOps C e.1.1 e.1.2 e.2.1 e.2.2 +
      (finishChecked weight C.flatPlan (draws n weight) e).2 ≤ armFactor n*2^budgetBits n := by
  subst d weight
  exact arm_bound ⟨ws,os,rfl,within,hd,ok,e⟩ hl hb

/-- Retrieve the split, radius, sampled primes, target and address tapes from
the very same history that supplies the checked answer. -/
noncomputable def measuredTrial (n : ℕ) (ws : List ℕ) (pass : Tested n ws)
    (h : IntegerDenseRun.History n ws pass) : Option (IntegerDenseRun.Pair ws.length) × ℕ :=
  let C := arms ws _ (radii n ws) (IntegerDenseRun.valid n ws) pass h.1
  let out := ordinaryFinish ws C h.2
  (out.1,dictionaryOps C h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2 + out.2)

theorem measuredTrial_value (n : ℕ) (ws : List ℕ) (pass : Tested n ws) (h : IntegerDenseRun.History n ws pass) :
    (measuredTrial n ws pass h).1 = IntegerDenseRun.result n ws pass h := by
  simp only [measuredTrial,ordinaryFinish_eq,finishChecked_value]
  rfl

theorem measuredTrial_work (n : ℕ) (ws : List ℕ) (pass : Tested n ws)
    (h : IntegerDenseRun.History n ws pass) (hl : ws.length ≤ maxLen n) (hb : ws.sum.size ≤ maxLen n) :
    (measuredTrial n ws pass h).2 ≤ armFactor n*2^budgetBits n := by
  obtain ⟨i,e⟩ := h
  have hi : i.val≤ws.length := (Nat.le_of_lt_succ i.isLt).trans (min_le_left ..)
  have len : (ws.take i.val).length=i.val := by simp [List.length_take,Nat.min_eq_left hi]
  have sf : (ws.take i.val).length≤2*budgetBits n := len.le.trans
    ((Nat.le_of_lt_succ i.isLt).trans (min_le_right ..))
  simp only [measuredTrial, ordinaryFinish_eq]
  exact trial_bound (n:=n) (List.take_append_drop i.val ws) (radii n ws i)
    (by simp only [radii,len]) (IntegerDenseRun.valid n ws i) (pass i) sf hl hb e

/-- A finite trace space and an interpreter returning both the output and the
work incurred in dense dictionary trials and their terminal checks. -/
structure Joint (Y : Type) [Fintype Y] [DecidableEq Y] (p : Law (Option Y)) (limit : ℕ) where
  Trace : Type
  finite : Fintype Trace
  law : @Law Trace finite
  run : Trace → Option Y × ℕ
  output : @mapLaw Trace (Option Y) finite _ _ law (fun t => (run t).1) = p
  bound : ∀ t, (run t).2 ≤ limit

/-- The observable law is that of the original dense branch. The work bound
charges reached dictionary trials and their terminal checks. A short relation
found before these trials has zero cost in this particular counter. -/
noncomputable def denseJoint (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n)
    (hb : ws.sum.size≤maxLen n) :
    Joint (IntegerDenseRun.Pair ws.length) (IntegerDenseRun.run n ws)
      (repetitions n ws*(armFactor n*2^budgetBits n)) := by
  classical
  unfold IntegerDenseRun.run
  split
  next z _ =>
    refine ⟨Unit,inferInstance,pureLaw (),fun _ => (some z,0),?_,fun _ => Nat.zero_le _⟩
    apply law_eq_of_expect
    intro f
    rw [DenseAlgorithmLaw.map_expect,pure_expect,pure_expect]
  next eq =>
    let pass := IntegerDenseRun.tested_of_empty n ws eq
    let r := repetitions n ws
    let step := measuredTrial n ws pass
    refine ⟨Tape (IntegerDenseRun.History n ws pass) r, inferInstance,
      tapeLaw (IntegerDenseRun.trial n ws pass) r, retryRead step,?_,?_⟩
    · rw [retry_marginal]
      congr 2
      funext h
      exact measuredTrial_value n ws pass h
    · exact retry_work step _ (fun h => measuredTrial_work n ws pass h hl hb)

end PESS.IntegerRunResources
