import Analysis.QRACMPreparedTapedSearch

/-! Native division-and-remainder instructions for the packed prepared
search address's tape index, lift, table row, and correction rank. -/
namespace PESS.QRACMPrepared

open WindowCappedPivot WindowCappedTables PivotAccess
open WordArithmeticProgram QuantumAlg

noncomputable section

set_option maxHeartbeats 1500000

/-- The arithmetic is shared by the two address arms. `offset` is zero for
the left arm and the left address count for the right arm. -/
def tapeArmProgram (w stride offset inner cap : ℕ) : Program w 1 12 :=
  .step (.const (BitVec.ofNat w stride)) <|
  .step (.remainder 0 1) <|
  .step (.divide 0 1) <|
  .step (.const (BitVec.ofNat w offset)) <|
  .step (.subtract 2 4) <|
  .step (.const (BitVec.ofNat w inner)) <|
  .step (.const (BitVec.ofNat w cap)) <|
  .step (.divide 5 6) <|
  .step (.remainder 5 6) <|
  .step (.divide 9 7) <|
  .step (.remainder 9 7) <|
  .done _

private theorem tapeArmProgram_eval (w stride offset inner cap : ℕ) (u : Fin 1 → BitVec w) :
    let v := (tapeArmProgram w stride offset inner cap).eval u
    let a := (u 0 % BitVec.ofNat w stride) - BitVec.ofNat w offset
    v 3 = u 0 / BitVec.ofNat w stride ∧ v 8 = a / BitVec.ofNat w inner ∧
      v 10 = (a % BitVec.ofNat w inner) / BitVec.ofNat w cap ∧
      v 11 = (a % BitVec.ofNat w inner) % BitVec.ofNat w cap := by
  simp [tapeArmProgram,Program.eval,Op.eval,Fin.snoc]

/-- At every valid packed address of this arm the hardware words contain
exact natural division/remainder results. -/
theorem tapeArmProgram_words (w stride offset inner cap index : ℕ)
    (hi : index<2^w) (hs : stride<2^w) (ho : offset<2^w) (hI : inner<2^w) (hc : cap<2^w)
    (arm : offset ≤ index%stride) :
    let v := (tapeArmProgram w stride offset inner cap).eval (fun _ => BitVec.ofNat w index)
    let a := index%stride-offset
    (v 3).toNat = index/stride ∧ (v 8).toNat = a/inner ∧
      (v 10).toNat = (a%inner)/cap ∧ (v 11).toNat = (a%inner)%cap := by
  dsimp only
  obtain ⟨h0,h1,h2,h3⟩ := tapeArmProgram_eval w stride offset inner cap (fun _ => BitVec.ofNat w index)
  rw [h0,h1,h2,h3]
  have norm (x : ℕ) (hx : x<2^w) : (BitVec.ofNat w x).toNat=x :=
    by simp [Nat.mod_eq_of_lt hx]
  have sub : ((BitVec.ofNat w index % BitVec.ofNat w stride)-BitVec.ofNat w offset).toNat=index%stride-offset := by
    have hb : (BitVec.ofNat w offset) ≤ (BitVec.ofNat w index % BitVec.ofNat w stride) := by
      change (BitVec.ofNat w offset).toNat ≤ (BitVec.ofNat w index % BitVec.ofNat w stride).toNat
      rwa [BitVec.toNat_umod,norm offset ho,norm index hi,norm stride hs]
    rw [BitVec.toNat_sub_of_le hb,BitVec.toNat_umod,norm offset ho,norm index hi,norm stride hs]
  simp only [BitVec.toNat_udiv,BitVec.toNat_umod,sub,norm index hi,norm stride hs,norm inner hI,norm cap hc,and_self]


/-- The selected numeric arm decodes the addresses in the literal mixed-radix
search ordering, with no row or rank search. -/
theorem tapeArmProgram_coordinates (w stride offset inner cap ticket lift row rank : ℕ)
    (hi : offset+(rank+cap*row+inner*lift)+stride*ticket<2^w)
    (hs : stride<2^w) (ho : offset<2^w) (hI : inner<2^w) (hc : cap<2^w)
    (address : offset+(rank+cap*row+inner*lift)<stride) (hrow : rank+cap*row < inner) (hrank : rank<cap) :
    let index := offset+(rank+cap*row+inner*lift)+stride*ticket
    let v := (tapeArmProgram w stride offset inner cap).eval (fun _ => BitVec.ofNat w index)
    (v 3).toNat = ticket ∧ (v 8).toNat = lift ∧ (v 10).toNat = row ∧ (v 11).toNat = rank := by
  let rest := offset+(rank+cap*row+inner*lift)
  let index := rest+stride*ticket
  have ss : 0<stride := Nat.zero_lt_of_lt address
  have innerPos : 0 < inner := Nat.zero_lt_of_lt hrow
  have capPos : 0<cap := Nat.zero_lt_of_lt hrank
  have rem : index%stride=rest := by
    change (rest+stride*ticket)%stride=rest
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt address]
  have low : offset ≤ index%stride := by rw [rem]; exact Nat.le_add_right _ _
  have D := tapeArmProgram_words w stride offset inner cap index hi hs ho hI hc low
  dsimp only at D ⊢
  change ((tapeArmProgram w stride offset inner cap).eval (fun _ => BitVec.ofNat w index) 3).toNat = ticket ∧ _
  have ht : index/stride=ticket := by
    change (rest+stride*ticket)/stride=ticket
    rw [Nat.add_mul_div_left _ _ ss,Nat.div_eq_of_lt address,zero_add]
  have hL : (index%stride-offset)/inner=lift := by
    rw [rem,show rest-offset=rank+cap*row+inner*lift by unfold rest; omega,
      Nat.add_mul_div_left _ _ innerPos,Nat.div_eq_of_lt hrow,zero_add]
  have rr : (index%stride-offset)%inner=rank+cap*row := by
    rw [rem,show rest-offset=rank+cap*row+inner*lift by unfold rest; omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hrow]
  have hrw : ((index%stride-offset)%inner)/cap=row := by
    rw [rr,Nat.add_mul_div_left _ _ capPos,Nat.div_eq_of_lt hrank,zero_add]
  have hrk : ((index%stride-offset)%inner)%cap=rank := by
    rw [rr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hrank]
  exact ⟨D.1.trans ht,D.2.1.trans hL,D.2.2.1.trans hrw,D.2.2.2.trans hrk⟩

variable {q : ℕ}

private abbrev armCap (ws : List ℕ) (d : ℕ) := correctionCap d 0 (SmallSchedule.w ws d)
private abbrev armInner (ws : List ℕ) (d : ℕ) := (4000*SmallSchedule.w ws d)*armCap ws d

private theorem halfAddressOrder_value (ws : List ℕ) (d q : ℕ) (a : Address ws d q) :
    (halfAddressOrder ws d q a).val = a.2.2.val+armCap ws d*a.2.1.val+armInner ws d*a.1.val := by
  simp [halfAddressOrder,finProdFinEquiv_apply_val]

/-- The native mixed-radix decoder from either proof-arm's explicit rank. -/
theorem tapeArmProgram_fromOrder (left right : List ℕ) (dl dr t : ℕ) (side : Bool)
    (w : ℕ) (j : Fin t)
    (a : if side then Address right dr q else Address left dl q)
    (fit : let stride := halfAddressCount left dl q+halfAddressCount right dr q
      let embed : Addresses left right dl dr q := if h : side then .inr (cast (by simp [h]) a)
        else .inl (cast (by simp [h]) a)
      (tapeAddressOrder left right dl dr t (j,embed)).val<2^w ∧ stride<2^w) :
    let stride := halfAddressCount left dl q+halfAddressCount right dr q
    let ws := if side then right else left
    let d := if side then dr else dl
    let address : Address ws d q := cast (by cases side <;> rfl) a
    let embed : Addresses left right dl dr q := if h : side then .inr (cast (by simp [h]) a)
      else .inl (cast (by simp [h]) a)
    let index := (tapeAddressOrder left right dl dr t (j,embed)).val
    let v := (tapeArmProgram w stride (if side then halfAddressCount left dl q else 0)
      (armInner ws d) (armCap ws d)).eval (fun _ => BitVec.ofNat w index)
    (v 3).toNat = j.val ∧ (v 8).toNat = address.1.val ∧
      (v 10).toNat = address.2.1.val ∧ (v 11).toNat = address.2.2.val := by
  have bounds (ws : List ℕ) (d : ℕ) (a : Address ws d q) :
      a.2.2.val+armCap ws d*a.2.1.val < armInner ws d := by
    have hb := Nat.mul_le_mul_right (armCap ws d) (Nat.succ_le_of_lt a.2.1.isLt)
    have hc : a.2.2.val < armCap ws d := a.2.2.isLt
    rw [Nat.succ_mul, Nat.mul_comm a.2.1.val] at hb
    change armCap ws d*a.2.1.val + armCap ws d ≤ armInner ws d at hb
    omega
  cases side
  · simp only [Bool.false_eq_true,ite_false,dite_false,cast_eq] at fit ⊢
    let L := halfAddressCount left dl q
    let R := halfAddressCount right dr q
    have haddr := (halfAddressOrder left dl q a).isLt
    rw [halfAddressOrder_value] at haddr
    have idx : (tapeAddressOrder left right dl dr t (j,.inl a)).val =
        0+(a.2.2.val+armCap left dl*a.2.1.val+armInner left dl*a.1.val)+(L+R)*j.val := by
      simp [tapeAddressOrder,finProdFinEquiv_apply_val,halfAddressOrder_value,L,R]
    rw [idx] at fit ⊢
    have hinner : armInner left dl ≤ L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hcap : armCap left dl ≤ armInner left dl := Nat.le_mul_of_pos_left _ a.2.1.pos
    have leftFit := (Nat.le_add_right L R).trans_lt fit.2
    exact tapeArmProgram_coordinates w (L+R) 0 (armInner left dl) (armCap left dl) j.val a.1.val a.2.1.val a.2.2.val
      fit.1 fit.2 (by positivity) (hinner.trans_lt leftFit)
      (hcap.trans_lt (hinner.trans_lt leftFit)) (by simpa using haddr.trans_le (Nat.le_add_right L R))
      (bounds left dl a) a.2.2.isLt
  · simp only [ite_true,dite_true,cast_eq] at fit ⊢
    let L := halfAddressCount left dl q
    let R := halfAddressCount right dr q
    have haddr := (halfAddressOrder right dr q a).isLt
    rw [halfAddressOrder_value] at haddr
    have idx : (tapeAddressOrder left right dl dr t (j,.inr a)).val =
        L+(a.2.2.val+armCap right dr*a.2.1.val+armInner right dr*a.1.val)+(L+R)*j.val := by
      simp [tapeAddressOrder,finProdFinEquiv_apply_val,halfAddressOrder_value,L,R]
    rw [idx] at fit ⊢
    have hinner : armInner right dr ≤ R := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hcap : armCap right dr ≤ armInner right dr := Nat.le_mul_of_pos_left _ a.2.1.pos
    have leftFit := (Nat.le_add_right L R).trans_lt fit.2
    have rightFit := (Nat.le_add_left R L).trans_lt fit.2
    exact tapeArmProgram_coordinates w (L+R) L (armInner right dr) (armCap right dr) j.val a.1.val a.2.1.val a.2.2.val
      fit.1 fit.2 leftFit (hinner.trans_lt rightFit)
      (hcap.trans_lt (hinner.trans_lt rightFit)) (Nat.add_lt_add_left haddr L)
      (bounds right dr a) a.2.2.isLt

private def tapeArmOutputs (w : ℕ) : Fin (w + (w + (w+w))) → Fin 12 × Fin w :=
  Fin.addCases (fun j => (3,j)) (Fin.addCases (fun j => (8,j))
    (Fin.addCases (fun j => (10,j)) (fun j => (11,j))))

def nativeTapeArm (w stride offset inner cap : ℕ) [NeZero w] :=
  WordArithmeticNative.native (tapeArmProgram w stride offset inner cap) (tapeArmOutputs w)

theorem nativeTapeArm_events (w stride offset inner cap : ℕ) [NeZero w] :
    (nativeTapeArm w stride offset inner cap).eventCost.card ≤
      12*(w+1+473*(w+1)^2)+8*w := by
  have h := WordArithmeticNative.native_event_bound (tapeArmProgram w stride offset inner cap) (tapeArmOutputs w)
  have hs : (tapeArmProgram w stride offset inner cap).steps = 11 := rfl
  rw [hs] at h
  exact h.trans_eq (by ring)

end
end PESS.QRACMPrepared
