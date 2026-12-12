import Analysis.QRACMPhysicalHistory
import Analysis.QRACMPhysicalProgram

/-! Count the amplification instructions in order. Both directions
invoke the table stage, but their spectral and rank costs differ. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open DenseAlgorithmTape

open QuantumPreparation
variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

variable [NeZero (l.length+r.length)]
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ) (j : Fin (outerCap r))
local notation "sp₀" => spectralStageEvents l r n₀ (3*(n₀+2)) (factorPrecision n₀) (scaling n₀) B (n₀+25) small.le


local notation "rc₀" => recoveryStageCosts (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t

def directionCost (inv : Bool) :=
  sectorEvents l r q inv + sp₀ inv +
    ((rc₀).1+2*copies n₀*nativeTrialInitEvents Addr) + routedStages l r q

def programEvents :=
  startEvents l r q +
    events (frame n₀) (directionCost l r q small t B false)
      (directionCost l r q small t B true) (amplificationCode j.val) +
    resetEvents q n₀ (factorPrecision n₀) l r

def programReads := reads (rc₀).2 (amplificationCode j.val)

private theorem regroup (a f b u d z w m j : ℕ) :
    a + ((j+1)*(f+u+d) + j*(b+u+d) + j*(z+w)) + m =
    a + sourceCalls j*u + ((j+1)*f+j*b+j*(z+w)+m) + sourceCalls j*d := by
  rw [sourceCalls_eq]
  ring

theorem program_events : programEvents l r q small t B j = historyEvents l r q small t B j := by
  rw [programEvents,events,sum_charge]
  exact regroup ..

omit [NeZero q] in
theorem program_reads : programReads l r q t j = coreReads l r q t j := reads_eq ..

include red
theorem program_resources (balance : l.length ≤ r.length) :
    let u := usage routing scratch l r q small B t j
    programEvents l r q small t B j ≤ u.nativeEvents ∧
    programReads l r q t j = u.tableReads ∧ scheduledBits l r q t B ≤ u.activeBits ∧
    cells l r t ≤ u.retainedRecords := by
  rw [program_events,program_reads]
  exact history_resources l r q red small t B j balance

end
end PESS.QRACMPhysicalBudget
