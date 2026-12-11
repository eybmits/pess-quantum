import Analysis.QRACMPhysicalRecoveryBits
import Analysis.QRACMPhysicalSpectralBits
import Analysis.QRACMPhysicalReadback
import Analysis.QRACMPhysicalOriginal

/-! A fixed layout for a sampler call. Reuse decoder scratch across
stages and keep the first-trial inputs while the candidates are filled.
The two directions of recovery each pay for a full readback. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open DenseAlgorithmTape FiniteAbelianUniformExecution

def scratch (n : ℕ) :=
  bitBound (outerBits n) + (4*n+2) + QRACMSectorBudget.bitCap n +
    (16*(frame n+1)+4) + spectralSpace n + recoverySpace n

theorem scratch_poly : Bounded scratch := by
  let V := variable_bound
  let O := uniform_space_poly register_poly.2.1
  let S := QRACMSectorBudget.polynomials.2
  let F := register_poly.1
  let P := spectral_space_poly
  let R := recovery_space_poly
  exact bound_of% O+(4*V+2)+S+(16*(F+1)+4)+P+R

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

def routedStages :=
  2*copies n₀ * ∑ k : Fin (searchCap Addr), allPortEvents l r q k.val

omit [NeZero q] in
theorem routed_stages_bound :
    routedStages l r q ≤ iterations l r q * routing n₀ := by
  unfold routedStages iterations
  rw [Nat.mul_assoc (2*copies n₀) (searchCap Addr)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _k : Fin (searchCap Addr), routing n₀ :=
      Finset.sum_le_sum (fun k _ => all_ports_bound l r q k.val)
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,Fintype.card_fin]

def scheduledGates :=
  coreGates l r q small t B j + sourceCalls j.val*routedStages l r q

def scheduledScratch :=
  bits (outerCap r) + QuantumNativeShift.interfaceWidth (readoutBits q) +
    (bits (QRACMSectorRank.count l r)+QRACMSectorExecution.qubits l r q+2) +
    NativeZeroReflection.physicalBits (frame n₀) + spectralBits q l r B +
    (wordBits (firstTrialWord (w:=n₀) (trialRefs (copies n₀))).code n₀ +
      ticketSpace n₀+2*(n₀+1)*(readSpace n₀+routeArm n₀)+nativeTrialInitEvents Addr)

def scheduledBits :=
  seedBits n₀ + frame n₀ + (tapedHalfMarkerCosts (q:=q) l r d₁ d₂ (n₀+1) t).2.2 +
    scheduledScratch l r q B

include red small
theorem scheduled_scratch (balance : l.length ≤ r.length) :
    scheduledScratch l r q B ≤ scratch n₀ := by
  have O := (QRACMNativeRanks.bounds (outerCap r) _ (outer_bound l r)).2
  have R := (native_readout_cost q n₀ small.le).2.2
  have S := (QRACMSectorBudget.bounds l r q red balance small false).2
  have Z := NativeZeroReflection.physicalBits_bound (frame n₀)
  have P := spectral_bits q l r small B
  have I := (ticket_bounds l r q red small).2.2
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add O R) S) Z) P)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (trial_bits n₀) _) _) I)

theorem scheduled_usage (balance : l.length ≤ r.length) :
    let u := usage routing scratch l r q small B t j
    scheduledGates l r q small t B j ≤ u.nativeEvents ∧
    coreReads l r q t j = u.tableReads ∧ scheduledBits l r q t B ≤ u.activeBits := by
  refine ⟨?_,rfl,?_⟩
  · have H := Nat.mul_le_mul_left (sourceCalls j.val) (routed_stages_bound l r q)
    rw [←Nat.mul_assoc] at H
    exact Nat.add_le_add_left H _
  · exact Nat.add_le_add (Nat.add_le_add_left (recovery_bound l r q red small t).2 _)
      (scheduled_scratch l r q red small B balance)

end
end PESS.QRACMPhysicalBudget
