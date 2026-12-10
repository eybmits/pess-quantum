import Analysis.QRACMPreparedPaddedSampler
import Analysis.QRACMPreparedRecovery
import Analysis.QRACMHalfTestExecution
import Analysis.QRACMModularRunRecovery

/-! Full-list attempts without an injectivity promise. All words receive
distinct binary names. The same table mixture, validation and searches run
whether the keys of the halves are injective or not. -/
namespace PESS.QRACMTotalAttempt
open scoped BigOperators
open QuantumUniformSolver DenseBin DenseAlgorithmLaw DenseAlgorithmTape ModularBranchLaw PivotAccess
open QRACMPrepared WindowCappedPivot WindowCappedTables WindowCappedHalves
open PaperWindowHalves QuantumAmplification
noncomputable section
open Classical
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

variable (l r : List ℕ) (q : ℕ) [NeZero q]

abbrev width := l.length+r.length
def radius (s : List ℕ) := s.length/10
private theorem rad_le (s : List ℕ) : radius s ≤ s.length := Nat.div_le_self ..

def sampler (B : ℕ) : Law (Option (ZMod q)) :=
  if h : q ≤ 2^(width l r) then
    paddedAngleSampler (q:=q) l r (radius l) (radius r) (rad_le _) (rad_le _) h B
  else pureLaw none

def afterSample (B : ℕ) : Law (Option (Witness (l++r))) :=
  if ready : (∀ x∈l++r,x<q) ∧ q<2^(width l r) then
    (QRACMModularRunRecovery.sampled l r q ready.1 ready.2 (sampler l r q B)).output
  else sampledRecovery l r (radius l) (rad_le _) (sampler l r q B)

theorem afterSample_eq (B : ℕ) : afterSample l r q B =
    sampledRecovery l r (radius l) (rad_le _) (sampler l r q B) := by
  unfold afterSample; split
  · exact QRACMModularRunRecovery.sampled_output ..
  · rfl

def attempt (B : ℕ) : Law (Option (Witness (l++r))) :=
  thenLaw (QRACMHalfTestExecution.countedOutput l r q) (afterSample l r q B)

theorem attempt_eq (B : ℕ) : attempt l r q B=thenLaw (QRACMHalfTests.tests l r q)
    (sampledRecovery l r (radius l) (rad_le _) (sampler l r q B)) := by
  exact congrArg₂ thenLaw (QRACMHalfTestExecution.countedOutput_eq l r q) (afterSample_eq l r q B)

theorem sound (B : ℕ) (xy : Witness (l++r))
    (bad : ¬PaddedDense.originalSolution (l++r) q (ModularBranchLaw.raw xy)) :
    (attempt l r q B).weight (some xy) = 0 := by
  rw [attempt_eq]
  exact QuantumUniformSolver.thenLaw_support _ _ _ (QRACMHalfTests.sound l r q)
    (sampledRecovery_sound l r (radius l) (rad_le _) _) xy bad

theorem success_bound (ell : 4 ≤ width l r) (bal : l.length ≤ r.length) (hQ : q ≤ 2^(width l r))
    (B : ℕ) (hB : 0 < B) (lo : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) l r)) ≤ B)
    (hi : B ≤ 2*ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) l r))) :
    (29403:ℝ)/12800000 ≤ success (attempt l r q B) := by
  rw [attempt_eq]
  by_cases inj : Function.Injective (key l q) ∧ Function.Injective (key r q)
  · apply le_trans _ (AlgorithmComposition.success_then_second _ _)
    rw [sampler,dite_eq_left hQ]
    exact paddedAngleAttempt_success l r (radius l) (radius r) (rad_le _) (rad_le _) (radius l)
      (rad_le _) inj.1 inj.2 ell bal hQ B hB lo hi
  · exact (by norm_num : (29403:ℝ)/12800000 ≤ 1/4).trans
      ((QRACMHalfTests.noninjective l r q inj).trans (AlgorithmComposition.success_then_first _ _))

end
end PESS.QRACMTotalAttempt
