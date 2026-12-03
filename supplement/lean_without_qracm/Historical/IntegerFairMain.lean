import Historical.IntegerFairComposition
import Historical.IntegerDenseFairExecution
import Historical.IntegerMeasuredFairExecution
import Historical.IntegerDrawCount
import Historical.IntegerTicketArray

/-! The physical whole-input hybrid execution, including ordinary draws
and the work of dictionary recovery on the very history that produces the
answer. The separate memory modules count the words in individual buffers. -/
namespace PESS.IntegerFairMain
open HybridExecution DenseBin DenseAlgorithmLaw IntegerStructure IntegerWorstCaseRun
open IntegerFairComposition IntegerHeadlineThreshold IntegerHeadlineBudget IntegerRunResources
open PESSProof.Historical.ModularCost Polynomial

noncomputable section
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
attribute [local irreducible] IntegerDenseFairExecution.costPolynomial IntegerMeasuredFairExecution.workPolynomial IntegerOrdinaryOverhead.polynomial

private def setupFactor {R : Type*} [CommSemiring R] (n : R) :=
  6*(4*maxLen n+1)+1+12*(n+maxLen n+1)+64

def densePolynomial : ℕ[X] := setupFactor X+IntegerDenseFairExecution.costPolynomial

private theorem cap_add (a b : ℕ[X]) {n S t : ℕ} (one : 1≤S) (h : t≤a.eval n) :
    t+b.eval n*S ≤ (a+b).eval n*S := by
  rw [eval_add,Nat.add_mul]
  exact Nat.add_le_add_right (h.trans (by simpa using Nat.mul_le_mul_left (a.eval n) one)) _

def dense (n : ℕ) : Dense n (densePolynomial.eval n*2^budgetBits n) (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro ws hl hb
  obtain ⟨w,ordinary⟩ := IntegerDenseFairExecution.resources n ws hl hb
  let P : Phase (IntegerDenseFairRun.run n ws) (IntegerDenseFairExecution.costPolynomial.eval n*2^budgetBits n)
      (IntegerQuantumRun.bitPolynomial.eval n) :=
    ⟨IntegerDenseFairExecution.run n ws,IntegerDenseFairExecution.output n ws,w,fun t =>
      ⟨(ordinary t).2.1.trans_le (Nat.zero_le _),(ordinary t).2.2⟩⟩
  apply (P.charge (IntegerDrawCount.counted n ws).2).relax
  unfold densePolynomial
  apply cap_add (n:=n) (S:=2^budgetBits n) (t:=(IntegerDrawCount.counted n ws).2) (setupFactor X) IntegerDenseFairExecution.costPolynomial (Nat.one_le_pow _ _ (by decide))
  apply (IntegerDrawCount.counted_spec n ws).2.trans
  simp only [setupFactor,maxLen,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  change ws.length ≤ 2*n+3 at hl
  omega

def low (n : ℕ) : Low n (IntegerMeasuredFairExecution.workPolynomial.eval n*2^budgetBits n)
    (IntegerQuantumRun.bitPolynomial.eval n) := by
  intro q _ l r fit len split small red
  let d := rad_le l.length
  let B := 2^block n (l++r).length
  refine ⟨IntegerMeasuredFairExecution.lowExec l r q d B,IntegerMeasuredFairExecution.low_output l r q d B,
    IntegerMeasuredFairExecution.low_work l r q n fit len split small red d,?_⟩
  intro t
  refine ⟨?_,IntegerMeasuredFairExecution.low_no_reads l r q n d fit len t⟩
  simpa [IntegerQuantumRun.bitPolynomial,NativeSamplerSpace.inputPolynomial,inputScale]
    using IntegerMeasuredFairExecution.low_qubits l r q n d fit len t

def run {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) := (original a hp (low n) (dense n)).exec

def timePolynomial : ℕ[X] :=
  4*IntegerOrdinaryOverhead.polynomial+IntegerMeasuredFairExecution.workPolynomial+(X+1)*densePolynomial

theorem certified {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let E := run a hp
    E.output=IntegerFairOriginal.run a hp ∧
    (2:ℝ)/3 ≤ success E.output ∧
    (∀ z, ¬Collision a z → E.output.weight (some z)=0) ∧
    E.WorkBound ((timePolynomial.eval n*2^budgetBits n:ℕ):ℝ) ∧
    (∀ h, (E.usage h).activeBits≤IntegerQuantumRun.bitPolynomial.eval n ∧ (E.usage h).tableReads=0) := by
  unfold run timePolynomial
  exact IntegerFairComposition.certify IntegerMeasuredFairExecution.workPolynomial densePolynomial IntegerQuantumRun.bitPolynomial low dense a hp

end
end PESS.IntegerFairMain
