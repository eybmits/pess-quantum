import Historical.IntegerQuantumSchedule
import Historical.IntegerWorstCaseRun
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The native-event projection of the original integer experiment. All
classical operations, including the two dense branches, are outside this
counter. The returned law agrees exactly with the whole solver's law. -/
namespace PESS.IntegerQuantumRun
open HybridExecution IntegerQuantumSchedule IntegerHeadlineBudget IntegerHeadlineThreshold
open IntegerSmallRun IntegerStructure IntegerSmallPlan DenseBin DenseAlgorithmLaw
open SmallSchedule ModularBranchLaw PivotAccess PaddedDense PESSProof.Dictionary
open PESSProof.Historical.ModularCost QuantumUniformSolver

noncomputable section
open Classical

abbrev time (n : ℕ) := (2*budgetBits n+2)*(16384*2^budgetBits n*NativeSamplerCost.inputPolynomial (inputScale n))
abbrev bits (n : ℕ) := NativeSamplerSpace.inputPolynomial (inputScale n)

private theorem radius_le (h : ℕ) : radius h ≤ h := by have := (radius_bounds h).1; omega

private def rawLow (n q : ℕ) [NeZero q] (l r : List ℕ) : Execution (Option (SmallOriginal.Tag l q (radius l.length))) :=
  match balancedTest l (radius l.length) with
  | some _ => classicalStep (pureLaw (some (Sum.inl ())))
  | none => (schedule l r q (radius l.length) (radius_le _) (guessSchedule (2^block n (l++r).length))).mapped
      (Option.map Sum.inr)

private theorem raw_output (n q : ℕ) [NeZero q] (l r : List ℕ) :
    (rawLow n q l r).output = SmallOriginal.run l r q (radius l.length) (radius_le _) (2^block n (l++r).length) := by
  cases h : balancedTest l (radius l.length) with
  | some z => simp only [rawLow,SmallOriginal.run,h,classicalStep,Execution.atom_output]
  | none => simp only [rawLow,SmallOriginal.run,h,Execution.mapped_output,schedule_output]

private theorem raw_bound (n q : ℕ) [NeZero q] (l r : List ℕ)
    (len : (l++r).length≤n) (hq : q<2^(l++r).length) :
    Bound (rawLow n q l r) (time n) (bits n) := by
  unfold rawLow
  split
  next => exact classical_bound _ _ _
  next =>
    have bounds := IntegerSmallResources.quantum_caps (residueWeights (q:=q) (l++r)) len hq
    have each := bounds.2
    have H := schedule_bound l r q (radius l.length) (radius_le _) _ (bits n)
      (fun b hb pos => ⟨(each b hb pos).1,(each b hb pos).2.1,(each b hb pos).2.2⟩)
    have cap : (IntegerHeadlineSampler.samplerCap (residueWeights (q:=q) (l++r)) (2^block n (l++r).length):ℝ) ≤
        (time n : ℕ) := by simpa only [time,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using bounds.1
    refine bound_map _ _ ⟨fun h => (H.work h).trans cap,H.space,H.reads⟩

private def low (n q : ℕ) [NeZero q] (l r : List ℕ) : Execution (Option (Witness (l++r))) :=
  (rawLow n q l r).mapped (fun o => check (l++r) q (o.bind fun a =>
    (SmallOriginal.result l r q (radius l.length) a).map mergePair))

private def joined (n q : ℕ) [NeZero q] (l r : List ℕ) :=
  (low n q l r).followed (classicalStep (IntegerSmallPadded.run n q (l++r)))

private theorem joined_output (n q : ℕ) [NeZero q] (l r : List ℕ) :
    (joined n q l r).output = IntegerSmallPrefix.joinedRun n q l r := by
  unfold joined low
  rw [Execution.followed_output,Execution.mapped_output,raw_output,classicalStep,Execution.atom_output]
  rfl

private theorem finish_classically {A : Type} [Fintype A] (e : Execution (Option A)) (p : Law (Option A))
    {u b : ℕ} (h : Bound e u b) : Bound (e.followed (classicalStep p)) u b :=
  bound_follow e (classicalStep p) (u:=u) (v:=0) (bits:=b) h (classical_bound p b 0)

private theorem low_bound (n q : ℕ) [NeZero q] (l r : List ℕ) (len : (l++r).length≤n)
    (hq : q<2^(l++r).length) : Bound (low n q l r) (time n) (bits n) := by
  unfold low
  apply bound_map
  exact raw_bound n q l r len hq

private theorem joined_bound (n q : ℕ) [NeZero q] (l r : List ℕ) (len : (l++r).length≤n)
    (hq : q<2^(l++r).length) : Bound (joined n q l r) (time n) (bits n) :=
  finish_classically (low n q l r) (IntegerSmallPadded.run n q (l++r)) (low_bound n q l r len hq)

private def prefixExec {n m q : ℕ} [NeZero q] (a : Fin m → ℕ) (hq : q<2^m) :=
  let xs := ModularOriginalMasks.words q (fun i => (a i:ℤ))
  let hm := (PaperModular.prefix_bounds (NeZero.pos q) hq).1
  (joined n q (xs.take (block n xs.length)) (xs.drop (block n xs.length))).mapped
    (Option.map fun u => (ModularOriginalMasks.indexSet hm (raw u).1,ModularOriginalMasks.indexSet hm (raw u).2))

private theorem prefix_output {n m q : ℕ} [NeZero q] (a : Fin m → ℕ) (hq : q<2^m) :
    (prefixExec (n:=n) a hq).output = IntegerSmallPrefix.prefixRun n q a hq := by
  unfold prefixExec IntegerSmallPrefix.prefixRun AlgorithmComposition.push
  rw [Execution.mapped_output,joined_output]

private theorem prefix_bound {n m q : ℕ} [NeZero q] (a : Fin m → ℕ) (hq : q<2^m) (hmn : m≤n) :
    Bound (prefixExec (n:=n) a hq) (time n) (bits n) := by
  obtain ⟨hl,h,_,_⟩ := ModularOriginalMasks.reduced_prefix (fun i => (a i:ℤ)) (NeZero.pos q) hq
  unfold prefixExec
  apply bound_map
  apply joined_bound <;> rw [List.take_append_drop]
  · exact hl.trans hmn
  · exact h

def small {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :=
  let p := make a hp (window_ok a hn hs)
  letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  (prefixExec (n:=n) p.weights p.key.fits).mapped
    (Option.map fun u => p.key.liftPair u.1 u.2)

theorem small_output {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :
    (small a hp hn hs).output=IntegerSmallRun.run a hp hn hs := by
  let p := make a hp (window_ok a hn hs)
  let : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  unfold small IntegerSmallRun.run AlgorithmComposition.push
  rw [Execution.mapped_output,prefix_output (n:=n) p.weights p.key.fits]

theorem small_bound {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :
    Bound (small a hp hn hs) (time n) (bits n) := by
  let p := make a hp (window_ok a hn hs)
  let : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  exact bound_map (prefixExec (n:=n) p.weights p.key.fits) _ (prefix_bound p.weights p.key.fits p.len)

def run {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) : Execution (Option (IntegerWorstCaseRun.Pair n)) :=
  if hn : 32≤n then
    if hs : Small a then small a hp hn hs else classicalStep (IntegerLargeRun.run a)
  else classicalStep (pureLaw (IntegerFiniteRun.output a))

theorem output {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (run a hp).output = IntegerWorstCaseRun.run a hp := by
  by_cases hn : 32≤n
  · by_cases hs : Small a
    · simp only [run,IntegerWorstCaseRun.run,dite_eq_left hn,dite_eq_left hs,small_output]
    · simp only [run,IntegerWorstCaseRun.run,dite_eq_left hn,dite_eq_right hs,classicalStep,Execution.atom_output]
  · simp only [run,IntegerWorstCaseRun.run,dite_eq_right hn,classicalStep,Execution.atom_output]

/-- The native-sampler operations, live quantum workspace and coherent
table reads are bounded on every complete history of a solver returning
the original-input witness pair. -/
theorem resources {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    Bound (run a hp) (time n) (bits n) := by
  unfold run
  split
  next => split
          next => exact small_bound _ _ _ _
          next => exact classical_bound _ _ _
  next => exact classical_bound _ _ _

open Polynomial

/-- Concrete original-length polynomials for the native quantum resources. -/
def gatePolynomial : ℕ[X] :=
  (2*X+2)*16384*(10^24*12^15*(8*(X+1)+30)^15)
def bitPolynomial : ℕ[X] := 10^20*12^15*(8*(X+1)+30)^15

theorem certified {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let e := run a hp
    (2:ℝ)/3 ≤ success e.output ∧
    (∀ z, ¬IntegerWorstCaseRun.Collision a z → e.output.weight (some z)=0) ∧
    e.NativeBound ((gatePolynomial.eval n * 2^budgetBits n : ℕ) : ℝ) ∧
    (∀ h, (e.usage h).activeBits ≤ bitPolynomial.eval n ∧ (e.usage h).tableReads=0) := by
  obtain ⟨success,sound⟩ := IntegerWorstCaseRun.correct a hp
  have h := resources a hp
  dsimp only
  refine ⟨(output a hp) ▸ success,(output a hp) ▸ sound,?_,?_⟩
  · have lim : time n ≤ gatePolynomial.eval n * 2^budgetBits n := by
      have hn : budgetBits n ≤ n := by unfold budgetBits; omega
      simp only [gatePolynomial,eval_mul,eval_add,eval_pow,eval_X,eval_ofNat,eval_one]
      unfold time NativeSamplerCost.inputPolynomial inputScale
      calc
        _ = (2*budgetBits n+2)*16384*(10^24*12^15*(8*(n+1)+30)^15)*2^budgetBits n := by ring
        _ ≤ _ := by gcongr
    intro z
    exact ((run a hp).workBound_native _ h.work z).trans (by exact_mod_cast lim)
  · intro z
    refine ⟨?_,h.reads z⟩
    simpa [bitPolynomial,bits,NativeSamplerSpace.inputPolynomial,inputScale] using (h.space z).1

end
end PESS.IntegerQuantumRun
