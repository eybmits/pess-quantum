import Historical.IntegerFairMain

/-! Ordinary preparation for the measured modular arm. The same phase
covers a failed short-relation test and a success before any sampling. -/
namespace PESS.ModularLowWork
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerFairComposition
open IntegerMeasuredFairJoint PESSProof.Dictionary PivotAccess QuantumUniformSolver Polynomial

/-- Build the dyadic guesses by doubling one ordinary word per list entry. -/
def guesses : ℕ → ℕ → List ℕ × ℕ
  | 0, _ => ([],1)
  | count+1, value =>
    let tail := guesses count (2*value)
    (value::tail.1,tail.2+4)

theorem guesses_spec (count value : ℕ) :
    (guesses count value).1 = (List.range count).map (fun i => value*2^i) ∧
      (guesses count value).2 = 4*count+1 := by
  induction count generalizing value with
  | zero => simp [guesses]
  | succ count ih =>
    obtain ⟨v,c⟩ := ih (2*value)
    rw [List.range_succ_eq_map]
    simp only [guesses,v,c,List.map_cons,List.map_map,pow_zero,mul_one,
      List.cons.injEq,true_and]
    constructor
    · apply List.map_congr_left
      intro i _
      change 2*value*2^i = value*(2^i*2)
      ring
    · omega

theorem guess_values (k : ℕ) : (guesses (k+2) 1).1=guessSchedule (2^k) := by
  simp [guessSchedule,(guesses_spec (k+2) 1).1]

private def earlyCost (l r : List ℕ) (q : ℕ) (z : List Sign) : ℕ :=
  let xy := liftEarly r (pos z, neg z)
  2*z.length+2*r.length+4+(finish l r q xy).2

private theorem early_bound (l r : List ℕ) (q : ℕ) (z : List Sign) (len : z.length=l.length) :
    earlyCost l r q z ≤ 9*(l.length+r.length)+18 := by
  let xy := liftEarly r (pos z,neg z)
  have H := pairCheck_work (l++r) q (ModularBranchLaw.mergePair xy)
  change 2*z.length+2*r.length+4+
      ((pairCheck (l++r) q (ModularBranchLaw.mergePair xy)).2+xy.1.1.length+xy.2.1.length+2) ≤ _
  simp only [xy,liftEarly,pos,neg,List.length_map,List.length_append,len] at H ⊢
  omega

/-- The selector returns the same sign vector as the test used by the sampler.
A hit pays the cost of forming both masks, lifting them and checking them. -/
def preparation (v : ℕ) (l r : List ℕ) (q : ℕ) : ℕ :=
  let R := IntegerRadiusWork.run l.length
  let T := IntegerShortWork.test l R.1
  let G := guesses (block v (l.length+r.length)+2) 1
  R.2 + T.2 + G.2 + (T.1.elim 0 (earlyCost l r q)) + 4

def testFactor {R : Type*} [CommSemiring R] (v : R) :=
  (v+1)*(4*(7*v+(2*v+3)+18)+8*v+17)+v+3

def overhead {R : Type*} [CommSemiring R] (v : R) :=
  testFactor v + (10*v+9)+(4*(v+2)+1)+(9*v+18)+4

noncomputable def polynomial : ℕ[X] := overhead X + IntegerMeasuredFairExecution.workPolynomial

private theorem preparation_bound (v : ℕ) (l r : List ℕ) (q : ℕ)
    (fits : q<2^(l++r).length) (len : (l++r).length≤v)
    (within : l.length≤2*budgetBits v) (red : ∀ x∈l++r,x<q) :
    preparation v l r q ≤ overhead v * 2^budgetBits v := by
  have M : l.length+r.length≤v := by simpa only [List.length_append] using len
  have H : l.length≤v := by omega
  have padded := (IntegerSmallResources.padded_dimensions v q (l++r) len fits red).2
  have sumle : l.sum ≤ (PaddedDense.padded (l++r) q).sum := by simp [PaddedDense.padded]
  have bits := (Nat.size_le_size sumle).trans padded
  have t := IntegerShortWork.test_work v l within
  have testBound : (IntegerShortWork.test l (radius l.length)).2 ≤ testFactor v * 2^budgetBits v := by
    apply t.trans
    unfold testFactor
    gcongr
  have early : ((IntegerShortWork.test l (radius l.length)).1.elim 0 (earlyCost l r q)) ≤ 9*v+18 := by
    cases hit : (IntegerShortWork.test l (radius l.length)).1 with
    | none => exact Nat.zero_le _
    | some z =>
      rw [IntegerShortWork.test_value] at hit
      exact (early_bound _ _ _ _ (balancedTest_correct_output hit).1).trans (by omega)
  have k : block v (l.length+r.length) ≤ v := (min_le_left ..).trans M
  let extras := (10*v+9)+(4*(v+2)+1)+(9*v+18)+4
  have scale : extras ≤ extras*2^budgetBits v := by
    simpa using Nat.mul_le_mul_left extras (Nat.one_le_pow (budgetBits v) 2 (by decide))
  have total := Nat.add_le_add testBound scale
  dsimp only [preparation]
  rw [IntegerRadiusWork.run_value,IntegerRadiusWork.run_cost,(guesses_spec _ _).2]
  change _ ≤ (testFactor v+(10*v+9)+(4*(v+2)+1)+(9*v+18)+4)*2^budgetBits v
  rw [show testFactor v+(10*v+9)+(4*(v+2)+1)+(9*v+18)+4=testFactor v+extras by dsimp [extras]; omega,Nat.add_mul]
  change (IntegerShortWork.test l (radius l.length)).2 + extras ≤ _ at total
  dsimp only [extras] at total
  omega

/-- Cost and read guarantees refer to a single execution, including the
ordinary preparation. Its output law is the measured low-excess law. -/
noncomputable def phase (v : ℕ) : Low v (polynomial.eval v * 2^budgetBits v)
    (IntegerQuantumRun.bitPolynomial.eval v) := by
  intro q _ l r fits len split small red
  let low := IntegerFairMain.low v q l r fits len split small red
  apply (low.charge (preparation v l r q)).relax
  have h := preparation_bound v l r q fits len (split.trans_le (min_le_right ..)) red
  rw [polynomial,eval_add,Nat.add_mul]
  have e : (overhead X : ℕ[X]).eval v = overhead v := by
    simp [overhead,testFactor]
  rw [e]
  exact Nat.add_le_add_right h _

end PESS.ModularLowWork
