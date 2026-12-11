import Analysis.QRACMPhysicalRegisters
import Analysis.QRACMPhysicalSpectralRate
import Analysis.QRACMPhysicalTables

/-! Running-time account for the component words of one measured
amplification history. Layout operations are charged separately. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables
open NumericSamplerResources SearchExecution DenseAlgorithmTape
open QuantumSourceCircuit QuantumAlg
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def startFactor (n : ℕ) :=
  QRACMNativeRanks.eventBound (outerBits n) + 6009*(2*n+2)^3 + (4*n+3)

def callFactor (n : ℕ) :=
  QRACMSectorBudget.gateCap n + QRACMSectorBudget.gateCap n + spectral n + spectral n +
    (120*(frame n+1)+29) + 1

def coreFactor (n : ℕ) := startFactor n + stageFactor n*(recoveryFactor n+callFactor n)

theorem core_poly : Bounded coreFactor := by
  let V := variable_bound
  obtain ⟨F,O,_,_⟩ := register_poly
  have E : Bounded (fun n => FiniteAbelianUniformExecution.gateBound (outerBits n)) :=
    bound_of% 3*(O+2*(12*((O+1)+1+86*((O+1)+1)^2)+2)+8)+120*(O+1)+30
  have S : Bounded startFactor := bound_of% E+O+1+6009*(2*V+2)^3+(4*V+3)
  let G := QRACMSectorBudget.polynomials.1
  let P := spectral_polynomials.1
  have C : Bounded callFactor := bound_of% G+G+P+P+(120*(F+1)+29)+1
  let T := stage_poly
  let R := recovery_polynomials.1
  exact bound_of% S+T*(R+C)

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable [NeZero (l.length+r.length)]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "S" => ((q:ℝ)^((11:ℝ)/40))
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ)
variable (j : Fin (outerCap r))

def iterations := 2*copies n₀*searchCap Addr

def startEvents :=
  QRACMNativeRanks.events (outerCap r) +
    phaseGateCount q (readoutBits q) (timeBits_valid q) + (4*n₀+3)

def sectorEvents (inverse : Bool) :=
  FiniteAbelianUniformExecution.cost (QRACMSectorRank.count l r) inverse + QRACMSectorExecution.events l r q + 2

/-- Charge both directions on every call. The extra forward factor and
selector budget also covers resetting the selected label at final readout. -/
def callEvents :=
  let sp := spectralStageEvents l r n₀ (3*(n₀+2)) (factorPrecision n₀) (scaling n₀) B (n₀+25) small.le
  sectorEvents l r q false + sectorEvents l r q true + sp false + sp true +
    (NativeZeroReflection.circuit (frame n₀)).eventCost.card +
    (NativeZeroReflection.flagCircuit (frame n₀)).eventCost.card

def coreGates :=
  let c := recoveryStageCosts (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t
  startEvents l r q + sourceCalls j.val * (c.1+2*copies n₀*nativeTrialInitEvents Addr+callEvents l r q small B)

def coreReads :=
  sourceCalls j.val * (recoveryStageCosts (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ t).2

omit [NeZero (l.length+r.length)] in
theorem start_bound (hq : q<2^n₀) : startEvents l r q ≤ startFactor n₀ := by
  have h := (QRACMNativeRanks.bounds (outerCap r) _ (outer_bound l r)).1
  exact Nat.add_le_add_right (Nat.add_le_add h (native_readout_cost q n₀ hq.le).2.1) _

include red
omit [NeZero (l.length+r.length)] in
theorem call_bound (h₁ : l.length ≤ r.length) :
    callEvents l r q small B ≤ callFactor n₀ := by
  have H (v) := (QRACMSectorBudget.bounds l r q red h₁ small v).1
  have E (v) := spectral_bound q l r small B v
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (H false) (H true)) (E false)) (E true))
    (NativeZeroReflection.circuit_event_bound _)) (NativeZeroReflection.flagCircuit_events _).le

theorem core_bound (shortest : 2^n₀≤2*q) (h₁ : l.length ≤ r.length) (h₂ : r.length ≤ l.length+1) :
    ((coreGates l r q small t B j+coreReads l r q t j:ℕ):ℝ) ≤ (coreFactor n₀:ℝ)*S := by
  have hj : j.val < preparedCap (2^r.length) := j.isLt.trans_eq (outerCap_eq r)
  have st : 1 ≤ iterations l r q := Nat.mul_pos (by unfold copies; positivity) searchCap_pos
  have hprice : (startEvents l r q:ℝ) ≤ (startFactor n₀:ℝ)*S := by
    have one : 1≤S := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) (by norm_num)
    exact (Nat.cast_le.mpr (start_bound l r q small)).trans (le_mul_of_one_le_right (by positivity) one)
  have ca := (call_bound l r q red small B h₁).trans (Nat.le_mul_of_pos_left _ st)
  have H := Nat.add_le_add (recovery_bound l r q red small t).1 ca
  change _ ≤ iterations l r q*recoveryFactor n₀ + iterations l r q*callFactor n₀ at H
  rw [←Nat.mul_add] at H
  have eq : coreGates l r q small t B j+coreReads l r q t j =
      startEvents l r q + sourceCalls j.val*(recoveryEvents l r q t + callEvents l r q small B) := by
    unfold coreGates coreReads recoveryEvents
    dsimp only
    ring
  rw [eq]
  have hc := Nat.mul_le_mul_left (sourceCalls j.val) H
  rw [←Nat.mul_assoc] at hc
  have rate := stages l r q red small shortest h₁ h₂ j.val hj
  rw [Nat.cast_add,coreFactor,Nat.cast_add,add_mul]
  apply add_le_add hprice
  apply (Nat.cast_le (α:=ℝ)).mpr hc |>.trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans_eq
  rw [Nat.cast_mul]
  ring

end
end PESS.QRACMPhysicalBudget
