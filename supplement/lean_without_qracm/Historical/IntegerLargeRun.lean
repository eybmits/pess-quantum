import Historical.IntegerLargeSchedule
import Historical.IntegerDenseRun

/-! On the large-distance branch the list of keys and the order of all attempts
are computed from the input weights. Every successful dense attempt is decoded. -/
namespace PESS.IntegerLargeRun
open IntegerLargeSchedule IntegerStructure IntegerKey IntegerPermutation IntegerHeadlineBudget
open DenseBin DenseAlgorithmLaw

noncomputable def run {n : ℕ} (a : Fin n → ℕ) : Law (Option (Pair n)) :=
  IntegerLargeSchedule.run IntegerDenseRun.run a

theorem run_sound {n : ℕ} (a : Fin n → ℕ) (z : Pair n)
    (hz : (run a).weight (some z) ≠ 0) :
    z.1≠z.2 ∧ value a z.1=value a z.2 :=
  IntegerLargeSchedule.run_sound _ IntegerDenseRun.run_sound a z hz

theorem run_success {n : ℕ} (a : Fin n → ℕ) (promise : total a+1<2^n)
    (large : ((2^budgetBits n:ℕ):ℤ)^2*2^n < distance (weights (sorted a) n)^2) :
    (2:ℝ)/3 ≤ success (run a) :=
  IntegerLargeSchedule.run_success _ IntegerDenseRun.run_success a promise large

end PESS.IntegerLargeRun
