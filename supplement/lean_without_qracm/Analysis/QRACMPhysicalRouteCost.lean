import Analysis.QRACMPhysicalMask

/-! Routed marker and readback overhead. Count both directions of the
decoder and guard, the flag and mask, and copying each input register.
Each arm's two controllers can share the same scratch after uncomputation. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

def copyCost (n : ℕ) := 2*(4*ticket n+addressBits n+4*markerWidth n+3*n)+4
def routeArm (n : ℕ) := 2*(armEvents n+guardCost n)+maskBound n+copyCost n
def routing (n : ℕ) := (n+1)*(2*routeArm n+2*routeArm n)+2*frame n+4

theorem route_poly : Bounded routing ∧ Bounded routeArm := by
  let V := variable_bound
  obtain ⟨F,_,A,E⟩ := register_poly
  let T := ticket_poly
  let W := marker_polynomials.2
  have C : Bounded copyCost := bound_of% 2*(4*T+A+4*W+3*V)+4
  have G : Bounded guardCost := bound_of% 12*(4*T+1+602*(T+1)^2)+2
  have M : Bounded maskBound := bound_of% 12*(3*V+1+129*(V+1)^2)+2*(1+V)
  have D : Bounded routeArm := bound_of% 2*(E+G)+M+C
  exact ⟨bound_of% (V+1)*(2*D+2*D)+2*F+4,D⟩

variable (n : ℕ) [NeZero n]

def routeEvents (stride offset inner cap lo hi stage : ℕ) (s check : Bool) :=
  2*((nativeTapeArm (addressBits n) stride offset inner cap).eventCost.card +
    guardEvents (ticket n) lo hi stage s check) +
    (maskGate n).eventCost.card + copyCost n

def routeBits (stride offset inner cap lo hi stage : ℕ) (s check : Bool) :=
  let w := addressBits n
  wordBits (tapeArmProgram w stride offset inner cap) (4*w) +
    wordBits (armGuard (ticket n) lo hi stage s check) 1 +
    wordBits (maskProgram n) (1+n) + copyCost n

theorem route_limits (stride offset inner cap lo hi stage : ℕ) (s check : Bool) :
    routeEvents n stride offset inner cap lo hi stage s check ≤ routeArm n ∧
    routeBits n stride offset inner cap lo hi stage s check ≤ routeArm n := by
  obtain ⟨⟨E,G⟩,⟨U,V⟩⟩ := decoder_limits n stride offset inner cap lo hi stage s check
  obtain ⟨M,W⟩ := mask_limits n
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add E G)) M) _,?_⟩
  have S := Nat.add_le_add U V
  exact Nat.add_le_add_right (Nat.add_le_add (S.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))) W) _

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

local notation "I" => Fin (n₀+1)
variable [NeZero (l.length+r.length)]

def portEvents (i : I) (s check : Bool) (k : ℕ) :=
  let ws := if s then r else l
  let d := if s then d₂ else d₁
  let cap := correctionCap d 0 (SmallSchedule.w ws d)
  routeEvents n₀ (L₀+R₀) (if s then L₀ else 0) ((4000*SmallSchedule.w ws d)*cap) cap
    (armLow L₀ R₀ i.val s) (armHigh L₀ R₀ i.val s) k s check

def allPortEvents (k : ℕ) :=
  (∑ i : I, ((portEvents l r q i false true k + portEvents l r q i true true k) +
    (portEvents l r q i false false k + portEvents l r q i true false k))) + 2*frame n₀+4

omit [NeZero q] in
theorem all_ports_bound (k : ℕ) : allPortEvents l r q k ≤ routing n₀ := by
  have H (i : I) (s c : Bool) : portEvents l r q i s c k ≤ routeArm n₀ :=
    (route_limits ..).1
  unfold allPortEvents routing
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have e : (n₀+1)*(2*routeArm n₀+2*routeArm n₀) = ∑ _i : I, (2*routeArm n₀+2*routeArm n₀) := by
    rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,Fintype.card_fin]
  rw [e]
  apply Finset.sum_le_sum
  intro i _
  rw [two_mul]
  exact Nat.add_le_add (Nat.add_le_add (H i false true) (H i true true))
    (Nat.add_le_add (H i false false) (H i true false))

end
end PESS.QRACMPhysicalBudget
