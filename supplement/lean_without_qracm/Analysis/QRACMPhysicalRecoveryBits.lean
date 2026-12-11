import Analysis.QRACMPhysicalRouteCost

/-! Bound the storage used by a full name read, the ticket phase and
the first-success multiplexing circuit, including their input words. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open WindowCappedCoverage DenseAlgorithmTape

def readSpace (n : ℕ) :=
  200*(markerSteps n+5)*(markerWidth n+1)^2*(markerSteps n+1)+2*(n+1)
def ticketSpace (n : ℕ) := 200*(8+1)*(ticket n+1)^2*(6+1)+2
def recoverySpace (n : ℕ) :=
  choose n + ticketSpace n + 2*(n+1)*(readSpace n + routeArm n) + ticket n

theorem recovery_space_poly : Bounded recoverySpace := by
  let V := variable_bound
  obtain ⟨H,D⟩ := marker_polynomials
  let T := ticket_poly
  let R := route_poly.2
  have C : Bounded copies := bound_of% 20*(V+3)
  have S : Bounded choose := bound_of% 12*((C+C)*V+1+C*(3*V))+2*V
  have U : Bounded readSpace := bound_of% 200*(H+5)*(D+1)^2*(H+1)+2*(V+1)
  have A : Bounded ticketSpace := bound_of% 200*(8+1)*(T+1)^2*(6+1)+2
  exact bound_of% S+A+2*(V+1)*(U+R)+T

/-- This covers any selection of the flag and all original word bits. -/
def ReadFits (n q : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d) : Prop :=
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  ∀ out : Fin (ws.length+1) → Fin D.out × Fin w,
    TableWordQuantum.activeBits D.code out ≤ readSpace n

theorem read_fits (n q : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (len : ws.length ≤ n) (sm : ws.sum.size ≤ 2*n) (hd : d≤ws.length) (small : q<2^n) :
    ReadFits n q ws d z := by
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  have hw : w ≤ markerWidth n := width_bound ws d n len sm z hd q small
  have h : D.code.steps ≤ markerSteps n :=
    (halfMarkerCode_steps ws d z (0:Fin 4) 1 2 3).trans (step_bound ws d n len sm z)
  have ho : D.out+1 ≤ markerSteps n+5 := by rw [D.code.registers_eq]; omega
  intro out
  apply (TableWordQuantum.activeBits_polynomial D.code out).trans
  unfold readSpace
  gcongr

/-- Includes the ticket-zero phase and any other 2-input 8-register
arithmetic comparator, independently of the stage constant. -/
theorem comparator_fits {n w : ℕ} [NeZero w] (fit : w ≤ ticket n)
    (p : TableWordProgram.Program w 2 8) (out : Fin 8 × Fin w) :
    TableWordPhaseResources.activeBits p out ≤ ticketSpace n := by
  have k := p.registers_eq
  have h : p.steps = 6 := by omega
  apply (TableWordPhaseResources.activeBits_bound p out).trans
  unfold ticketSpace
  rw [h]
  gcongr

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

include red small
theorem recovery_storage :
    (∀ z : Settings l d₁, ReadFits n₀ q l d₁ z) ∧ (∀ z : Settings r d₂, ReadFits n₀ q r d₂ z) ∧
    (∀ (p : TableWordProgram.Program (nativeTicketWidth Addr) 2 8) out,
      TableWordPhaseResources.activeBits p out ≤ ticketSpace n₀) ∧
    nativeTrialInitEvents Addr ≤ ticket n₀ := by
  have sm := QRACMSectorBudget.span red small
  have sl := (Nat.size_le_size (Nat.le_add_right ..)).trans sm
  have sr := (Nat.size_le_size (Nat.le_add_left ..)).trans sm
  obtain ⟨_,tw,init⟩ := ticket_bounds l r q red small
  exact ⟨fun z => read_fits _ _ _ _ z (Nat.le_add_right ..) sl (Nat.div_le_self ..) small,
    fun z => read_fits _ _ _ _ z (Nat.le_add_left ..) sr (Nat.div_le_self ..) small,
    comparator_fits tw,init⟩

end
end PESS.QRACMPhysicalBudget
