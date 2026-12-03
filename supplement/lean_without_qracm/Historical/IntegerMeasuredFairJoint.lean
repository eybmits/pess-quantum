import Historical.IntegerMeasuredFair
import Historical.IntegerOriginalCosts

/-! Ordinary measured-target recovery on each reached fair low-branch trial.
A bounded-coin timeout immediately returns failure. -/
namespace PESS.IntegerMeasuredFairJoint
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmRejection ProbabilisticControl QuantumUniformSolver
open IntegerRunResources IntegerHeadlinePrimary IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerMeasuredSchedule IntegerMeasuredJoint IntegerMeasuredFair PaperBirthday CorrectionAccess
open PaperSimpleSampler PivotAccess ModularBranchLaw
open scoped BigOperators
noncomputable section
open Classical

/-- Check the measured modular pair with the counted sum and bit-comparison
implementations. Only a successful output carries the length certificates. -/
def pairCheck (ws : List ℕ) (q : ℕ) (xy : Mask × Mask) : Option (Witness ws) × ℕ :=
  let l := lengthIs ws.length xy.1
  let r := lengthIs ws.length xy.2
  if valid : l.1=true ∧ r.1=true then
    let a := sumKey ws xy.1
    let b := sumKey ws xy.2
    let eq := equalBits xy.1 xy.2
    let good := !eq.1 && a.1%q==b.1%q
    let checked : Witness ws := (⟨_,(lengthIs_value ..).1 valid.1⟩,⟨_,(lengthIs_value ..).1 valid.2⟩)
    (if good then some checked else none,l.2+r.2+a.2+b.2+eq.2+7)
  else (none,l.2+r.2+2)

theorem pairCheck_value (ws : List ℕ) (q : ℕ) (xy : Mask × Mask) :
    (pairCheck ws q xy).1=ModularBranchLaw.check ws q (some xy) := by
  simp only [pairCheck,lengthIs_value,ModularBranchLaw.check,PaddedDense.originalSolution,
    sumKey_value,equalBits_value,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  split <;> split <;> simp_all

theorem pairCheck_work (ws : List ℕ) (q : ℕ) (xy : Mask × Mask) : (pairCheck ws q xy).2≤5*ws.length+12 := by
  have l := lengthIs_work ws.length xy.1
  have r := lengthIs_work ws.length xy.2
  simp only [pairCheck]
  split
  · next h =>
    have hx := (lengthIs_value ..).1 h.1
    have a := sumKey_work ws xy.1
    have b := sumKey_work ws xy.2
    have e := equalBits_work xy.1 xy.2
    dsimp only; omega
  · dsimp only; omega

private theorem after_sound {ws os : List ℕ} {q d : ℕ} [NeZero q] (h : SmallSchedule.History ws q d)
    (xy : MaskPair × MaskPair) (found : afterSample ws os d (SmallSchedule.w ws d) (SmallSchedule.P ws d)
      (SmallSchedule.pr ws d) h.2 h.1=some xy) : validPair ws os (residue q) xy := by
  obtain ⟨o,z⟩ := h
  cases o with
  | none => contradiction
  | some r =>
    let _ : NeZero (modulus ws z.1.val) := ⟨Nat.mul_ne_zero (by omega) (SmallSchedule.pr ws d _ z.1.property).ne_zero⟩
    let _ : NeZero (modulus [] z.1.val) := ⟨Nat.mul_ne_zero (by decide) (SmallSchedule.pr ws d _ z.1.property).ne_zero⟩
    exact pair_sound z.2 (SmallSchedule.pr ws d _ z.1.property).pos _ _ _ found

/-- Charge the concatenations of both pivot masks before the final check. -/
def finish (ws os : List ℕ) (q : ℕ) (xy : MaskPair × MaskPair) :=
  let out := pairCheck (ws++os) q (mergePair xy)
  (out.1,out.2+xy.1.1.length+xy.2.1.length+2)

def recoverAgain (ws os : List ℕ) (q : ℕ) [NeZero q] (h : H ws q) :=
  let z := h.2
  let p := z.1.val
  let prime := SmallSchedule.pr ws (d ws) p z.1.property
  let _ : NeZero (modulus ws p) := ⟨Nat.mul_ne_zero (by omega) prime.ne_zero⟩
  let _ : NeZero (modulus [] p) := ⟨Nat.mul_ne_zero (by decide) prime.ne_zero⟩
  let w := SmallSchedule.w ws (d ws)
  h.1.bind fun r => IntegerMeasuredScan.recover ws os p (d ws) w z.2
    (correctionCap (d ws) os.length w) ((ws.sum+os.sum)/q) q r.val

theorem recoverAgain_eq (ws os : List ℕ) (q : ℕ) [NeZero q] (h : H ws q) :
    recoverAgain ws os q h = afterSample ws os (d ws) (SmallSchedule.w ws (d ws))
      (SmallSchedule.P ws (d ws)) (SmallSchedule.pr ws (d ws)) h.2 h.1 := by
  simp only [recoverAgain,afterSample,IntegerMeasuredScan.recover_eq]

def candidate (ws os : List ℕ) (q : ℕ) [NeZero q] (h : H ws q) : Option (Witness (ws++os)) × ℕ :=
  next (let s := IntegerMeasuredJoint.step ws os q h; (s.1,s.2))
    (fun z =>
      let out := recoverAgain ws os q z
      match out with
      | none => (none,1)
      | some xy => finish ws os q xy)

theorem candidate_value (ws os : List ℕ) (q : ℕ) [NeZero q] (h : H ws q) :
    (candidate ws os q h).1=ModularBranchLaw.check (ws++os) q (project ws os q (d ws) h) := by
  simp only [candidate,recoverAgain_eq,next_value,step_value,project]
  cases e : afterSample ws os (d ws) (SmallSchedule.w ws (d ws)) (SmallSchedule.P ws (d ws))
    (SmallSchedule.pr ws (d ws)) h.2 h.1 with
  | none =>
    have no : ¬ SmallSchedule.valid ws os q (d ws) h := by simp [SmallSchedule.valid,e]
    simp [no,ModularBranchLaw.check]
  | some xy =>
    have h₁ : SmallSchedule.valid ws os q (d ws) h := ⟨xy,e,after_sound h xy e⟩
    simp only [ite_eq_left h₁,Option.bind_some,e,Option.map_some,finish,pairCheck_value]

theorem candidate_work (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q<2^(ws++os).length) (len : (ws++os).length≤n)
    (split : ws.length=min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws++os,x<q) (h : H ws q) :
    (candidate ws os q h).2 ≤ (2*factor n+24*(n+1)+16)*2^budgetBits n := by
  have work := step_work ws os q n fits len split small red h
  have wslen : ws.length≤n := by rw [List.length_append] at len; omega
  have out (z : H ws q) :
      (match afterSample ws os (d ws) (SmallSchedule.w ws (d ws)) (SmallSchedule.P ws (d ws))
        (SmallSchedule.pr ws (d ws)) z.2 z.1 with
       | none => (none,1) | some xy => finish ws os q xy).2 ≤ 7*n+14 := by
    split
    · dsimp only; omega
    · next xy ok =>
      have hv := after_sound z xy ok
      have c := pairCheck_work (ws++os) q (mergePair xy)
      simp only [finish]
      obtain ⟨aa,_,bb,_⟩ := hv
      omega
  simp only [candidate,recoverAgain_eq]
  apply (next_work _ _ (7*n+14) (fun z _ => out z)).trans
  have hs : 1≤2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  have tail := Nat.mul_le_mul_left (7*n+15) hs
  nlinarith only [work,tail,hs]

end
end PESS.IntegerMeasuredFairJoint
