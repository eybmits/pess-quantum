import Analysis.QRACMPhysicalIntervals
import Analysis.QRACMPreparedArmWord

/-! Address routing on the full padded ticket register. Both the phase
and the readback paths use the same decoder, with different guards. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

instance ticketNe (n : ℕ) : NeZero (ticket n) := ⟨by unfold ticket; omega⟩
instance addressNe (n : ℕ) : NeZero (addressBits n) := ⟨by unfold addressBits; omega⟩

variable (l r : List ℕ) (q : ℕ) [NeZero q]
variable (red : ∀ a ∈ l++r, a < q) (small : q < 2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

variable (i : Fin (l.length+r.length+1)) (s check sector : Bool)
variable (j : Fin (searchCap (TapeAddress (q:=q) l r (l.length/10) (r.length/10) (l.length+r.length+1))))
variable (x : TicketSpace (TapeAddress (q:=q) l r (l.length/10) (r.length/10) (l.length+r.length+1)))

def enabled : Bool :=
  let w := ticket n₀
  let u : Fin 4 → BitVec w := ![BitVec.ofNat w x.2.1.val,BitVec.ofNat w x.1.val,
    BitVec.ofNat w x.2.2.val,booleanWord w sector]
  ((armGuard w (armLow L₀ R₀ i.val s) (armHigh L₀ R₀ i.val s) j.val s check).eval u 17).getLsbD 0

include red small
theorem enabled_iff :
    enabled l r q i s check sector j x = true ↔
      (∃ a : Addr, (rank₀ a).val = x.2.1.val ∧ i=a.1 ∧ s=branch a.2) ∧
        x.2.2=0 ∧ sector=s ∧ (check=true → j.val<x.1.val) := by
  obtain ⟨lo,hi⟩ := interval_size (q:=q) l r i s
  have fit := hi.trans_lt (address_fits l r q red small).1
  have high := fit.trans_le (Nat.pow_le_pow_right (n:=2) (by decide)
    (show addressBits n₀ ≤ ticket n₀ by unfold ticket; omega))
  have tickets := ticket_bounds l r q red small
  have cap : searchCap Addr ≤ 2^ticket n₀ :=
    (nativeTicketWidth_dimensions Addr).2.trans (Nat.pow_le_pow_right (by decide) tickets.2.1)
  have dim : searchDimension Addr ≤ 2^ticket n₀ := by
    unfold searchDimension
    rw [←indexBits_dimension]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ 2).trans tickets.1)
  have tag : 4 ≤ 2^ticket n₀ :=
    Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by unfold ticket; omega)
  rw [←interval_exact]
  have g := guard_correct _ _ _ _ _ _ _ s check sector (lo.trans_lt high) high (j.isLt.trans_le cap)
    (x.2.1.isLt.trans_le dim) (x.1.isLt.trans_le cap) (x.2.2.isLt.trans_le tag)
  simpa only [enabled,and_assoc,Fin.ext_iff,Fin.val_zero] using g

theorem decode_arm (a : if s then Address r d₂ q else Address l d₁ q) :
    let ws := if s then r else l
    let d := if s then d₂ else d₁
    let cap := correctionCap d 0 (SmallSchedule.w ws d)
    let addr : Address ws d q := cast (by cases s <;> rfl) a
    let emb : Addresses l r d₁ d₂ q := if h : s then .inr (cast (by simp [h]) a)
      else .inl (cast (by simp [h]) a)
    let ix := (rank₀ (i,emb)).val
    let v := (tapeArmProgram (addressBits n₀) (L₀+R₀) (if s then L₀ else 0)
      ((4000*SmallSchedule.w ws d)*cap) cap).eval (fun _ => BitVec.ofNat (addressBits n₀) ix)
    (v 3).toNat = i.val ∧ (v 8).toNat = addr.1.val ∧
      (v 10).toNat = addr.2.1.val ∧ (v 11).toNat = addr.2.2.val := by
  obtain ⟨h,k⟩ := address_fits l r q red small
  apply tapeArmProgram_fromOrder (q:=q) l r d₁ d₂ (n₀+1) s (addressBits n₀) i a
  exact ⟨Fin.isLt _ |>.trans h,k⟩

end
end PESS.QRACMPhysicalBudget
