import Analysis.QRACMPhysicalRecoveryRate
import Analysis.QRACMPhysicalTickets

/-! Binary register counts for the persistent joint state, mixed-radix
address decoder and independently measured outer stopping ticket. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared FiniteAbelianPolynomial WindowCappedPivot WindowCappedTables
open SearchExecution NumericSamplerResources QuantumSourceCircuit QuantumPaddedExecution
open PaperWindowTickets QuantumAngleEncoding
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

private local instance frameBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

def frame (n : ℕ) :=
  ((1+((n+coherentTimeBits n (3*(n+2)))+(n+1)))+(width (n+25)+1))+
    ((ticket n+(ticket n+2))*copies n+n)
def outerBits (n : ℕ) := n+7
def armEvents (n : ℕ) :=
  let w := addressBits n
  12*(w+1+473*(w+1)^2)+8*w

theorem register_poly : Bounded frame ∧ Bounded outerBits ∧ Bounded addressBits ∧ Bounded armEvents := by
  let V := variable_bound
  let T := ticket_poly
  let H := header_poly
  have C : Bounded copies := bound_of% 20*(V+3)
  have A : Bounded addressBits := bound_of% H+V+1
  have M : Bounded (fun n => coherentTimeBits n (3*(n+2))) := bound_of% 4*V+2*(3*(V+2))+1
  exact ⟨bound_of% ((1+((V+M)+(V+1)))+(V+25+5+1))+((T+(T+2))*C+V),bound_of% V+7,A,
    bound_of% 12*(A+1+473*(A+1)^2)+8*A⟩

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "m₀" => coherentTimeBits n₀ (3*(n₀+2))
local notation "Joint" => JointPreparedLayout (q:=q) l r d₁ d₂ (n₀+1) (copies n₀) n₀ m₀ n₀ (n₀+25)

theorem outer_bound : indexBits (outerCap r) ≤ outerBits n₀ := by
  apply indexBits_le _ _ (NeZero.pos _)
  rw [outerCap_eq]
  have h := (QuantumExcessExecution.naturalIterationCap_rounding (4*2^r.length)).1
  have sq := Nat.sqrt_le_self (4*2^r.length)
  have a : 2^r.length ≤ 2^n₀ := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have b : 0 < 2^n₀ := by positivity
  unfold outerBits preparedCap
  rw [pow_add _ n₀]
  change _ ≤ 2^n₀*128
  omega

include red small
theorem address_fits :
    Fintype.card Addr < 2^addressBits n₀ ∧
    halfAddressCount l d₁ q + halfAddressCount r d₂ q < 2^addressBits n₀ := by
  have h := Nat.size_le.mp (address_card l r q red small)
  refine ⟨h,lt_of_le_of_lt ?_ h⟩
  have counts (ws : List ℕ) (d : ℕ) : Fintype.card (Address ws d q) = halfAddressCount ws d q :=
    (Fintype.card_congr (halfAddressOrder ws d q)).trans (Fintype.card_fin _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,counts,counts]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem frame_card : Fintype.card Joint ≤ 2^frame n₀ := by
  have tickets := ticket_bounds l r q red small
  have cap : searchCap Addr ≤ 2^ticket n₀ :=
    (nativeTicketWidth_dimensions Addr).2.trans (Nat.pow_le_pow_right (by decide) tickets.2.1)
  have dim : searchDimension Addr ≤ 2^ticket n₀ := by
    unfold searchDimension
    rw [←indexBits_dimension]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_add_right _ 2).trans tickets.1
  have Q : sourceDimension q ≤ 2^n₀ := by
    rw [←indexBits_dimension]
    exact Nat.pow_le_pow_right (by decide) (indexBits_le q _ (NeZero.pos q) small.le)
  have name : Fintype.card (BitVec n₀) = 2^n₀ :=
    (Fintype.card_congr (show BitVec n₀ ≃ Fin (2^n₀) from
      ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩)).trans (Fintype.card_fin _)
  change Fintype.card (((Bool × ((BitVec n₀ × ZMod (2^m₀)) × (Fin (sourceDimension q) × Bool))) ×
      (Fin (2^width (n₀+25)) × Bool)) × ((Fin (copies n₀) → Fin (searchCap Addr) ×
        (Fin (searchDimension Addr) × Fin 4)) × Fin (2^n₀))) ≤ _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,name]
  unfold frame
  have expand (n m w u c : ℕ) :
      2^(((1+((n+m)+(n+1)))+(w+1))+((u+(u+2))*c+n)) =
        (2*((2^n*2^m)*(2^n*2))*(2^w*2))*((2^u*(2^u*4))^c*2^n) := by
    simp only [pow_add,pow_mul,pow_one]
    rfl
  rw [expand]
  gcongr

end
end PESS.QRACMPhysicalBudget
