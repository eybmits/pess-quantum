import Analysis.QRACMPhysicalPortsLayout
import Analysis.QRACMPhysicalDirections
import Analysis.QRACMPhysicalReset

/-! The measured state is computed from a blank register. It runs the
preparation and both reflection gates for the sampled number of rounds,
then uses the selector bit computed on the frequency column. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QuantumAmplification QuantumPreparation QuantumCleanCircuit QuantumHadamard
open QuantumAngleEncoding QuantumAngleCircuit QuantumAngleWorkspace QuantumSourceCircuit QuantumPaddedExecution
open WindowCappedPivot WindowCappedTables DenseAlgorithmTape SearchExecution
open PaperWindowTickets PaperWindowSearchCircuit NumericSamplerResources
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private local instance stateBV (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩


private local instance capNZ (A : Type) [Fintype A] [Nonempty A] : NeZero (searchCap A) :=
  ⟨Nat.ne_of_gt searchCap_pos⟩


variable (l r : List ℕ) (q : ℕ) [NeZero q]
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "m₀" => coherentTimeBits n₀ (3*(n₀+2))
local notation "A₀" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "J₀" => JointPreparedLayout (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)
local notation "N₀" => QRACMSectorRank.count l r
local notation "R₀" => FiniteAbelianUniform.Register N₀
variable (bal : l.length ≤ r.length) (small : q < 2^(l.length+r.length))

local notation "S₀" => QRACMSectorExecution.Source l r
local notation "keyed₀" => QRACMSectorSource.logicalOut l r q
local notation "src₀" => jointNativeCleanSource (q:=q) l r d₁ d₂ (n₀+1) m₀ n₀ (n₀+25) (n₀+2)
local notation "pos₀" => QRACMSectorSource.address l r

local notation "I₀" => Input l r q
local notation "e₀" => sectorWires l r q bal
variable (red : ∀ a ∈ l++r, a < q)

variable [NeZero (l.length+r.length)]
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ)
local notation "prev₀" => jointTrialInitialize (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)
local notation "recover₀" => jointRecovery l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25) t (Nat.div_le_self ..) (Nat.div_le_self ..) small.le
local notation "load₀" => liftLeft (Y:=RecoveryTail (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀) (paddedSpectralLoad m₀ n₀ (factorPrecision n₀) (scaling n₀) B (n₀+25) l r)
local notation "U₀" => jointPreparedInitialized l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25) t (Nat.div_le_self ..) (Nat.div_le_self ..) small.le (factorPrecision n₀) (scaling n₀) B

open PaperWindowHalves PaperWindowRecovery PaperWindowErasure PaperWindowValidated
open ModularBranchLaw DenseBin DenseAlgorithmLaw WindowCappedHalves
open Classical
local notation "log₀" => WithFlag q (ForwardScratch n₀ (3*(n₀+2)) × RecoveryWorkspace A₀ (n₀+2) n₀)
local notation "ld₀" => loadedColumn (q:=q) l r d₁ d₂ (n₀+1) (n₀+2) n₀ (n₀+25) (3*(n₀+2)) (factorPrecision n₀)
local notation "v₀" => jointReadoutInput l r d₁ d₂ (Nat.div_le_self ..) (Nat.div_le_self ..) small.le t B
local notation "pg₀" => jointProgram l r q bal small red

def selectedColumn (x : log₀) : J₀ :=
  let z := resetBasis (selected q n₀ (factorPrecision n₀) l r) x.1
  let d := x.2.1
  ((paddedFrequencyColumn m₀ n₀ d.2 d.1 true z.1,(0,z.2)),(x.2.2.1,x.2.2.2.toFin))

omit [NeZero (l.length+r.length)] in
include small in
theorem selected_column : selectedColumn l r q = ld₀ := by
  have E := funext (selected_eq q n₀ (factorPrecision n₀) l r small.le)
  unfold selectedColumn
  rw [E]
  rfl

def fromBlank (j : ℕ) : State J₀ :=
  (pg₀).runList (prepareJoint l r q bal small t B) (undoJoint l r q bal small t B)
    (amplificationCode j) (ket (origin l r q)) ∘ (e₀).symm

theorem blank_state (j : ℕ) :
    fromBlank l r q bal small red t B j = run ((U₀) src₀) (fun x => x.1.2.2) j :=
  run_on_joint (pg₀) (e₀) (rankUnit l r q) (U₀) src₀ (fun x => x.1.2.2)
    (fun x => (program_flag l r q bal small red x).symm)
    (sector_source l r q bal small) _ _
    (prepareJoint_eq l r q bal small t B) (undoJoint_eq l r q bal small t B) j

def readoutState (j : ℕ) := fromBlank l r q bal small red t B j ∘ selectedColumn l r q

private theorem copies_unfold (n : ℕ) : copies n = 20*(n+2+1) := rfl

set_option maxRecDepth 26000 in
theorem readout_state (j : ℕ) :
    readoutState l r q bal small red t B j = v₀ j := by
  simp only [readoutState,blank_state,selected_column l r q small,jointReadoutInput,copies_unfold,scaling]
  congr 5

def measureProgram (j : Fin (outerCap r)) : Law (Option (ZMod q)) :=
  nativeSampleLaw (readoutBits q) (readoutState l r q bal small red t B j.val) 1
    (by rw [readout_state]; exact readout_mass l r small t B j.val) (by decide)

theorem measure_program (j : Fin (outerCap r)) :
    measureProgram l r q bal small red t B j = ticketLaw l r small t B j := by
  simp only [measureProgram,ticketLaw,readout_state]

end
end PESS.QRACMPhysicalBudget
