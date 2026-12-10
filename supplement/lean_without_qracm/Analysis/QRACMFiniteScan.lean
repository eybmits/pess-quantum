import Historical.IntegerFiniteWork
import PESS.HybridExecution

/-! The finite-prefix branch runs the deterministic counted enumeration.
The original masks, ordinary work and absence of quantum table accesses
belong to the same execution. -/
namespace PESS.QRACMFiniteScan
open HybridExecution DenseBin DenseAlgorithmLaw
noncomputable section
open Classical
variable {n : ℕ} (a : Fin n → ℕ)

def execute :=
  let v := IntegerFiniteWork.run a
  Execution.atom (pureLaw v.1) [] {classicalOps:=v.2}

theorem output : (execute a).output=pureLaw (IntegerFiniteRun.output a) := by
  rw [execute,Execution.atom_output,IntegerFiniteWork.run_value]

theorem path (h : (execute a).History) :
    let u := (execute a).usage h
    u.work=(IntegerFiniteWork.run a).2 ∧ u.activeBits=0 ∧ u.tableReads=0 ∧ u.retainedRecords=0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end
end PESS.QRACMFiniteScan
