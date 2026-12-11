import Analysis.QRACMPhysicalPorts
import Analysis.QRACMPhysicalSelection

/-! The two halves of every tape entry XOR their masked outputs into a
common flag and name. Addition in ZMod 2 is the bitwise XOR law. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open WindowCappedCoverage DenseAlgorithmTape

def encoded {n : ℕ} (a : Option (BitVec n)) : Bool × BitVec n := (a.isSome,a.getD 0)

private theorem active_mask {n : ℕ} [NeZero n] (p : Bool × BitVec n) :
    maskPair n true p.1 p.2 = encoded (asCandidate p) := by
  rw [mask_correct]
  rcases p with ⟨b,v⟩
  cases b <;> rfl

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
variable (j : Fin (searchCap (TapeAddress (q:=q) l r (l.length/10) (r.length/10) (l.length+r.length+1))))
variable (check : Bool)
local notation "Trial" => readTapeTrial l r d₁ d₂ (n₀+1) rank₀ n₀ seeds h x

variable [NeZero (l.length+r.length)]

def portPair (a : Fin (n₀+1) × Bool) :=
  let p := port l r q seeds h a.1 a.2 x.2.1.val
  maskPair n₀ (enabled l r q a.1 a.2 check h.1 j x) p.1 p.2

include red small
theorem pair_spec (a : Fin (n₀+1) × Bool) :
    portPair l r q seeds h x j check a =
      if enabled l r q a.1 a.2 check h.1 j x then encoded Trial else (false,0) := by
  unfold portPair
  dsimp only
  cases e : enabled l r q a.1 a.2 check h.1 j x with
  | false => rw [mask_correct]; rfl
  | true =>
    obtain ⟨b,hb,ab,side,H⟩ := single_port l r q red small seeds h x j check a e
    rw [active_mask,H,ab,←hb,port_correct l r q red small seeds h b side]
    rfl

theorem xor_ports (F : Bool × BitVec n₀ → ZMod 2) (zero : F (false,0)=0) :
    (∑ a, F (portPair l r q seeds h x j check a)) =
      if check=true → j.val<x.1.val then F (encoded Trial) else 0 := by
  classical
  by_cases ok : check=true → j.val<x.1.val
  · rw [ite_eq_left ok]
    by_cases present : Trial = none
    · have hnone : encoded (none : Option (BitVec n₀)) = (false,0) := rfl
      simp only [pair_spec l r q red small,present,hnone,ite_self,zero,Finset.sum_const_zero]
    obtain ⟨a,ha⟩ := port_exists l r q red small seeds h x j check present ok
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),pair_spec l r q red small,ite_eq_left ha]
    intro b _ neq
    have off : enabled l r q b.1 b.2 check h.1 j x ≠ true :=
      fun hb => neq (unique_port l r q red small h x j check b a hb ha)
    rw [pair_spec l r q red small,ite_eq_right off,zero]
  · rw [ite_eq_right ok]
    apply Finset.sum_eq_zero
    intro b _
    have off : enabled l r q b.1 b.2 check h.1 j x ≠ true :=
      fun hb => ok ((enabled_iff l r q red small ..).mp hb).2.2.2
    rw [pair_spec l r q red small,ite_eq_right off,zero]

end
end PESS.QRACMPhysicalBudget
