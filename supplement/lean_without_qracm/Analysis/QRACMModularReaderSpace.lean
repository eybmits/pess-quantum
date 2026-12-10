import Analysis.QRACMModularReaderLayout
import Analysis.QRACMConcreteReaderWord
import PESS.TableWordSearch

/-! Address ranges of the measured modular search in the actual shared
reader's finite-word layout, including padded search states. -/
namespace PESS.QRACMModularReaderSpace
open QRACMModularReaderLayout QRACMConcreteTable QRACMConcretePayload
open PivotAccess ResidueFamily WindowCappedPivot PESSProof.Dictionary SearchExecution
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {ws os : List ℕ} {d : ℕ} (hd : d≤ws.length) (ok : balancedTest ws d=none)
variable (z : seed ws d)
abbrev c := C ws os d hd ok
abbrev Z := complete ws os d hd ok z
abbrev W := wordWidth (c (os:=os) hd ok) (Z (os:=os) hd ok z) .exact
instance : NeZero (W (os:=os) hd ok z) := ⟨(Nat.zero_lt_one.trans (word_width (c (os:=os) hd ok) (Z (os:=os) hd ok z) .exact 0 (Nat.zero_le _)).1).ne'⟩
variable (q : ℕ) [NeZero q]
abbrev A := domain ws os d q
abbrev N := ((ws.sum+os.sum)/q+1) * (4000*SmallSchedule.w ws d*correctionCap d os.length (SmallSchedule.w ws d))
abbrev base := slots ws os d hd ok

def order : A (ws:=ws) (os:=os) (d:=d) q ≃ Fin (Fintype.card (domain ws os d q)) :=
  (rank ws os d q).trans (finCongr (by simp [domain,QRACMRecovery.Addresses,SmallAddress,Fintype.card_prod]))

omit [NeZero q] in
theorem card_eq : Fintype.card (domain ws os d q)=N (ws:=ws) (os:=os) (d:=d) q := by
  simp [domain,QRACMRecovery.Addresses,SmallAddress,N,Fintype.card_prod]

instance : Nonempty (domain ws os d q) := by
  have pos : 0<SmallSchedule.w ws d := by unfold SmallSchedule.w ConcretePrimes.multiplicity; positivity
  exact ⟨⟨0,Nat.succ_pos _⟩,⟨0,by positivity⟩,⟨0,by unfold correctionCap; positivity⟩⟩

private theorem slots_le : base (os:=os) hd ok≤(c (os:=os) hd ok).addressSize := Nat.le_mul_of_pos_right _ (c (os:=os) hd ok).Tpos

/-- All addresses actually reached by padded Grover steps fit the same word. -/
theorem range (reduced : ∀ a∈ws++os,a<q) :
    searchDimension (domain ws os d q) ≤ 2^W (os:=os) hd ok z ∧ N (ws:=ws) (os:=os) (d:=d) q<2^W (os:=os) hd ok z ∧
    base (os:=os) hd ok<2^W (os:=os) hd ok z := by
  let c := c (os:=os) hd ok
  let B := wordBudget c (Z (os:=os) hd ok z) .exact
  let ell := ws.length+os.length
  have lim : c.addressSize≤B := by unfold B wordBudget; omega
  have span : base (os:=os) hd ok≤2^B.size := (slots_le (os:=os) hd ok).trans (lim.trans (Nat.lt_size_self B).le)
  have size := QRACMRecovery.address_bound ws os d q (SmallSchedule.w ws d) (4000*SmallSchedule.w ws d)
    (NeZero.pos q) reduced
  change Fintype.card (domain ws os d q)≤(ell+1)*base (os:=os) hd ok at size
  have poly : ell+1≤2^ell := Nat.lt_two_pow_self
  have cap := size.trans (Nat.mul_le_mul poly span)
  have extra : ell+B.size+1≤W (os:=os) hd ok z := by unfold W wordWidth; dsimp only [ell,B,c]; omega
  have twice : 2*Fintype.card (domain ws os d q)≤2^W (os:=os) hd ok z := calc
    _ ≤ 2*(2^ell*2^B.size) := Nat.mul_le_mul_left 2 cap
    _ = 2^(ell+B.size+1) := by rw [pow_add _ (ell+B.size),pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) extra
  have p := Fintype.card_pos (α:=domain ws os d q)
  have small := (word_width c (Z (os:=os) hd ok z) .exact 0 (Nat.zero_le _)).2.2.1
  refine ⟨searchDimension_bounds.2.le.trans twice,?_,(slots_le (os:=os) hd ok).trans_lt small⟩
  rw [←card_eq]; omega

theorem lift_fits (hq : q≤Population ws os) (v : ZMod q) (a : domain ws os d q) :
    v.val+q*a.1.val<2^W (os:=os) hd ok z := by
  have bounded : a.1.val≤(ws.sum+os.sum)/q := by have H := a.1.isLt; omega
  have vlim := v.val_lt
  have h : q*a.1.val≤ws.sum+os.sum := (Nat.mul_le_mul_left q bounded).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (ws.sum+os.sum) q)
  let B := wordBudget (c (os:=os) hd ok) (Z (os:=os) hd ok z) .exact
  have hf : v.val+q*a.1.val ≤ B := by unfold B wordBudget; omega
  exact hf.trans_lt ((Nat.lt_size_self B).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold B W wordWidth; omega)))

omit [NeZero q] in
theorem large_empty (v : ℕ) (a : domain ws os d q) (large : ws.sum+os.sum<v+q*a.1.val) :
    let c := c (os:=os) hd ok
    letI := c.modulusNe z
    QRACMRecovery.reader ws os d q (c.firstTable z) v a=none := by
  intro c
  let _ := c.modulusNe z
  unfold QRACMRecovery.reader
  cases E : PivotAccess.read (c.firstTable z) ws os (correctionCap d os.length (SmallSchedule.w ws d))
      (QRACMRecovery.target ws os q v a.1) a.2.1.val a.2.2.val with
  | none => rfl
  | some p =>
    have H := (read_sound _ _ _ _ _ _ _ E).2.2
    change fullKey ws os p=↑(v+q*a.1.val) at H
    rw [intKey] at H
    have H' : natKey ws os p=v+q*a.1.val := by exact_mod_cast H
    have bound : natKey ws os p≤ws.sum+os.sum := Nat.add_le_add (PESSProof.Integer.selectedSum_le ..) (PESSProof.Integer.selectedSum_le ..)
    omega

end
end PESS.QRACMModularReaderSpace
