import Analysis.QRACMPhysicalMask

/-! A port may fire only for a valid candidate and only on its own
sector. Every accepted read has a unique matching port. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open WindowCappedCoverage DenseAlgorithmTape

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

include red small
theorem unique_port (a b : Fin (n₀+1) × Bool) (ha : enabled l r q a.1 a.2 check h.1 j x = true) (hb : enabled l r q b.1 b.2 check h.1 j x = true) :
    a=b := by
  obtain ⟨⟨u,hu,ua,sa⟩,_⟩ := (enabled_iff l r q red small ..).mp ha
  obtain ⟨⟨v,hv,vb,sb⟩,_⟩ := (enabled_iff l r q red small ..).mp hb
  have eq := (rank₀).injective (Fin.ext (hu.trans hv.symm))
  subst v
  exact Prod.ext (ua.trans vb.symm) (sa.trans sb.symm)

theorem port_exists (present : Trial ≠ none) (active : check=true → j.val<x.1.val) :
    ∃ a : Fin (n₀+1) × Bool, enabled l r q a.1 a.2 check h.1 j x = true := by
  unfold readTapeTrial at present
  split at present
  · rename_i valid
    split at present
    · rename_i tag
      let a := (rank₀).symm ⟨x.2.1.val,valid⟩
      have side : h.1 = branch a.2 := by
        change readTapeAddress _ _ _ _ _ _ _ (h,a) ≠ none at present
        obtain ⟨k,b|b⟩ := a
        all_goals
          cases hh : h.1 <;> simp [readTapeAddress,hh,branch] at present ⊢
      refine ⟨(a.1,branch a.2),(enabled_iff l r q red small ..).mpr ?_⟩
      exact ⟨⟨a,by unfold a; rw [Equiv.apply_symm_apply],rfl,rfl⟩,tag,side,active⟩
    · contradiction
  · contradiction

theorem single_port (a : Fin (n₀+1) × Bool) (ha : enabled l r q a.1 a.2 check h.1 j x = true) :
    ∃ b : Addr, (rank₀ b).val=x.2.1.val ∧ a=(b.1,branch b.2) ∧ h.1=branch b.2 ∧
      Trial = readTapeAddress l r d₁ d₂ (n₀+1) n₀ seeds (h,b) := by
  obtain ⟨⟨b,hb,ab,sb⟩,tag,side,_⟩ := (enabled_iff l r q red small ..).mp ha
  refine ⟨b,hb,Prod.ext ab sb,side.trans sb,?_⟩
  have val := hb ▸ (rank₀ b).isLt
  have eq : (⟨x.2.1.val,val⟩:Fin (Fintype.card Addr)) = rank₀ b := Fin.ext hb.symm
  rw [readTapeTrial,dite_eq_left val,ite_eq_left tag,eq,Equiv.symm_apply_apply]

end
end PESS.QRACMPhysicalBudget
