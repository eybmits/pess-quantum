import Analysis.QRACMPhysicalGuard

/-! The two intervals belonging to each seed select exactly the requested
mixed-radix arm. No unused padded address passes a guard. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

private theorem slot {D a b i j : ℕ} (hb : b<D) (h : a+D*i ≤ b+D*j) : i≤j := by
  by_contra! less
  have K := Nat.mul_le_mul_left D (show j+1 ≤ i by omega)
  rw [Nat.mul_add,Nat.mul_one] at K
  omega

def armLow (L R i : ℕ) (s : Bool) := (if s then L else 0)+(L+R)*i
def armHigh (L R i : ℕ) (s : Bool) := (if s then L+R else L)+(L+R)*i

private theorem interval {L R i j a : ℕ} {s b : Bool} (fit : a<L+R)
    (side : L≤a ↔ b=true) :
    (armLow L R i s ≤ a+(L+R)*j ∧ a+(L+R)*j < armHigh L R i s) ↔
      (i=j ∧ s=b) := by
  constructor
  · intro h
    have low : 0+(L+R)*i ≤ a+(L+R)*j := by
      unfold armLow at h
      omega
    have high : 0+(L+R)*j ≤ 0+(L+R)*i := by
      by_contra! lt
      have hh : i<j := by
        by_contra! ge
        have m := Nat.mul_le_mul_left (L+R) ge
        omega
      have K := Nat.mul_le_mul_left (L+R) hh
      rw [Nat.mul_succ] at K
      unfold armHigh at h
      split at h <;> omega
    have ij : i = j := le_antisymm (slot fit low) (slot (by omega) high)
    subst j
    cases s <;> cases b <;> simp_all [armLow,armHigh]
    omega
  · rintro ⟨rfl,rfl⟩
    cases s <;> simp_all [armLow,armHigh]

variable {q : ℕ} [NeZero q]
variable (l r : List ℕ)
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
local notation "Addr" => TapeAddress (q:=q) l r d₁ d₂ (n₀+1)
local notation "L₀" => halfAddressCount l d₁ q
local notation "R₀" => halfAddressCount r d₂ q
local notation "rank₀" => tapeAddressOrder (q:=q) l r d₁ d₂ (n₀+1)

def branch {A B : Type} : A ⊕ B → Bool
  | .inl _ => false
  | .inr _ => true

omit [NeZero q] in
theorem interval_of_address (x : Addr) (i : Fin (n₀+1)) (s : Bool) :
    (armLow L₀ R₀ i.val s ≤ (rank₀ x).val ∧ (rank₀ x).val < armHigh L₀ R₀ i.val s) ↔
      i=x.1 ∧ s=branch x.2 := by
  rcases x with ⟨j,a|b⟩
  · have H := (halfAddressOrder l d₁ q a).isLt
    have E : (rank₀ (j,.inl a)).val = (halfAddressOrder l d₁ q a).val + (L₀+R₀)*j.val := by
      simp [tapeAddressOrder,finProdFinEquiv_apply_val]
    rw [E,interval (H.trans_le (Nat.le_add_right ..)) (b:=false) (by simp [not_le.mpr H])]
    simp [branch,Fin.ext_iff]
  · have H := (halfAddressOrder r d₂ q b).isLt
    have E : (rank₀ (j,.inr b)).val = L₀ + (halfAddressOrder r d₂ q b).val + (L₀+R₀)*j.val := by
      simp [tapeAddressOrder,finProdFinEquiv_apply_val]
    rw [E,interval (Nat.add_lt_add_left H L₀) (b:=true) (by simp)]
    simp [branch,Fin.ext_iff]

omit [NeZero q] in
theorem interval_size (i : Fin (n₀+1)) (s : Bool) :
    armLow L₀ R₀ i.val s ≤ armHigh L₀ R₀ i.val s ∧
    armHigh L₀ R₀ i.val s ≤ Fintype.card Addr := by
  have counts (ws : List ℕ) (d : ℕ) : Fintype.card (Address ws d q) = halfAddressCount ws d q :=
    (Fintype.card_congr (halfAddressOrder ws d q)).trans (Fintype.card_fin _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,counts,counts,Nat.mul_comm (n₀+1)]
  have hi := Nat.mul_le_mul_left (L₀+R₀) i.isLt
  rw [Nat.mul_succ] at hi
  cases s <;> simp only [armLow,armHigh,ite_true,Bool.false_eq_true,ite_false] <;> omega

omit [NeZero q] in
theorem interval_exact (i : Fin (n₀+1)) (s : Bool) (a : ℕ) :
    (armLow L₀ R₀ i.val s ≤ a ∧ a < armHigh L₀ R₀ i.val s) ↔
      ∃ x : Addr, (rank₀ x).val = a ∧ i=x.1 ∧ s=branch x.2 := by
  constructor
  · intro h
    let k : Fin (Fintype.card Addr) := ⟨a,h.2.trans_le (interval_size (q:=q) l r i s).2⟩
    refine ⟨(rank₀).symm k,by rw [Equiv.apply_symm_apply],?_⟩
    apply (interval_of_address ..).mp
    rw [Equiv.apply_symm_apply]
    exact h
  · rintro ⟨x,rfl,h⟩
    exact (interval_of_address ..).mpr h

end
end PESS.QRACMPhysicalBudget
