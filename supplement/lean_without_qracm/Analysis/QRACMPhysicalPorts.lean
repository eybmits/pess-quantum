import Analysis.QRACMPhysicalRouting

/-! Supply the half validator's four inputs directly from decoder wires.
The unselected arm also has a total, fixed-width input. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open WindowCappedCoverage DenseAlgorithmTape

def readPort {q : ℕ} (n : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (u : Fin 4 → BitVec (halfMarkerWidth ws d q z)) : Bool × BitVec n :=
  let w := halfMarkerWidth ws d q z
  let D := halfMarkerCode (w:=w) (q:=q) ws d z (0:Fin 4) 1 2 3
  let values := D.code.eval u
  ((values D.ok).getLsbD 0,BitVec.ofNat n ((values D.word).toNat % 2^ws.length))

def decodedPort {q : ℕ} [NeZero q] (n stride offset index : ℕ) (ws : List ℕ)
    (d : ℕ) (z : Settings ws d) (v : ZMod q) : Bool × BitVec n :=
  let cap := correctionCap d 0 (SmallSchedule.w ws d)
  let a := addressBits n
  let w := halfMarkerWidth ws d q z
  let p := tapeArmProgram a stride offset ((4000*SmallSchedule.w ws d)*cap) cap
  let digits := p.eval (fun _ => BitVec.ofNat a index)
  let u : Fin 4 → BitVec w := ![BitVec.ofNat w v.val,BitVec.ofNat w (digits 8).toNat,
    BitVec.ofNat w (digits 10).toNat,BitVec.ofNat w (digits 11).toNat]
  readPort (q:=q) n ws d z u

def asCandidate {n : ℕ} (p : Bool × BitVec n) : Option (BitVec n) :=
  if p.1 then some p.2 else none

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

variable (seeds : DenseAlgorithmTape.Tape (Seeds l r (l.length/10) (r.length/10)) (l.length+r.length+1))
variable (h : Bool × ZMod q) (i : Fin (l.length+r.length+1)) (s : Bool)
variable (x : TicketSpace (TapeAddress (q:=q) l r (l.length/10) (r.length/10) (l.length+r.length+1)))

def port (index : ℕ) : Bool × BitVec n₀ :=
  if s then decodedPort n₀ (L₀+R₀) L₀ index r d₂ (select seeds i).2 h.2
  else decodedPort n₀ (L₀+R₀) 0 index l d₁ (select seeds i).1 h.2

omit [NeZero q] in
private theorem port_name (n : ℕ) (ws : List ℕ) (d : ℕ) (z : Settings ws d) (v : ZMod q)
    (ix : Address ws d q) :
    asCandidate (readPort (q:=q) n ws d z (halfMarkerInputs ws d z v ix)) =
      halfMarkerName n ws d z v ix := rfl

attribute [local irreducible] readPort halfMarkerCode halfMarkerName asCandidate

include red small
theorem port_correct (a : Addr) (same : h.1=branch a.2) :
    asCandidate (port l r q seeds h a.1 (branch a.2) (rank₀ a).val) =
      readTapeAddress l r d₁ d₂ (n₀+1) n₀ seeds (h,a) := by
  rcases a with ⟨k,b|b⟩
  · have H := decode_arm l r q red small k false b
    simp only [Bool.false_eq_true,ite_false,dite_false,cast_eq] at H
    simp only [branch] at same
    simp only [port,branch,Bool.false_eq_true,ite_false,readTapeAddress,same]
    rw [←port_name]
    apply congrArg asCandidate
    unfold decodedPort
    dsimp only
    apply congrArg (readPort (q:=q) n₀ _ _ _)
    unfold halfMarkerInputs
    rw [H.2.1,H.2.2.1,H.2.2.2]
  · have H := decode_arm l r q red small k true b
    simp only [ite_true,dite_true,cast_eq] at H
    simp only [branch] at same
    simp only [port,branch,ite_true,readTapeAddress,same]
    rw [←port_name]
    apply congrArg asCandidate
    unfold decodedPort
    dsimp only
    apply congrArg (readPort (q:=q) n₀ _ _ _)
    unfold halfMarkerInputs
    rw [H.2.1,H.2.2.1,H.2.2.2]

end
end PESS.QRACMPhysicalBudget
