import Analysis.QRACMConcreteTable
import Analysis.QRACMConcreteCorrectionReader

/-! Address arithmetic and pivot-label load for the concrete padded QRACM
table. The address itself is a word, and the random labels are captured
before any query. -/
namespace PESS.QRACMConcreteAddressWord

open QRACMConcreteTable ResidueFamily TableWordProgram SignedWordProgram PivotAccess

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

private theorem coordinates (a : Address C) :
    let pos := C.coordinates.symm a
    pos.1.1.val=(a.val/C.T)/C.corrections ∧
    pos.1.2.val=(a.val/C.T)%C.corrections ∧
    pos.2.val=a.val%C.T := by
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  dsimp only [Equiv.symm_apply_apply]
  have h : (C.coordinates ((i,j),k)).val=k.val+C.T*(j.val+C.corrections*i.val) := by
    simp [Parameters.coordinates,finProdFinEquiv_apply_val]
  have corrPos : 0<C.corrections := by
    have := C.wpos
    unfold Parameters.corrections correctionCap
    positivity
  rw [h,Nat.add_mul_div_left _ _ C.Tpos,Nat.div_eq_of_lt k.isLt,zero_add,
    Nat.add_mul_div_left _ _ corrPos,Nat.div_eq_of_lt j.isLt,zero_add]
  simp [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt]

def labels (w : ℕ) (z : C.First) : Table w where
  size := C.labels
  entries := Vector.ofFn fun i : Fin C.labels => BitVec.ofNat w (z.2 i).val

def code {n : ℕ} (w : ℕ) (z : C.First) (a : Fin n) : Program w n (n+7) :=
  .step (.arithmetic (.const (BitVec.ofNat w C.T))) <|
  .step (.arithmetic (.divide (old a 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.remainder (old a 2) (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w C.corrections))) <|
  .step (.arithmetic (.remainder (fresh (n:=n) (k:=4) 1 (by decide))
    (fresh (n:=n) (k:=4) 3 (by decide)))) <|
  .step (.arithmetic (.divide (fresh (n:=n) (k:=5) 1 (by decide))
    (fresh (n:=n) (k:=5) 3 (by decide)))) <|
  .step (.read (labels C w z) (fresh (n:=n) (k:=6) 5 (by decide))) <|
  .done _

def rowOut {n : ℕ} : Fin (n+7) := fresh 5 (by decide)
def correctionOut {n : ℕ} : Fin (n+7) := fresh 4 (by decide)
def secondaryOut {n : ℕ} : Fin (n+7) := fresh 2 (by decide)
def labelOut {n : ℕ} : Fin (n+7) := fresh 6 (by decide)

/-- Every computed register uses the same coordinates as the concrete
decoder. One retained label is loaded by a single table read. -/
theorem code_correct {w n : ℕ} (z : C.First) (addr : Fin n) (a : Address C)
    (values : Fin n → BitVec w) (hinput : values addr=BitVec.ofNat w a.val)
    (width : C.addressSize < 2^w) :
    let F := (code C w z addr).eval values
    let pos := C.coordinates.symm a
    F rowOut=BitVec.ofNat w pos.1.1.val ∧
    F correctionOut=BitVec.ofNat w pos.1.2.val ∧
    F secondaryOut=BitVec.ofNat w pos.2.val ∧
    F labelOut=BitVec.ofNat w (z.2 pos.1.1).val := by
  have wpos := C.wpos
  have Tpos := C.Tpos
  have corrPos : 0<C.corrections := by unfold Parameters.corrections correctionCap; positivity
  have labelsPos : 0<C.labels := by unfold Parameters.labels; positivity
  have hT : C.T<2^w := (Nat.le_mul_of_pos_left _ (Nat.mul_pos labelsPos corrPos)).trans_lt width
  have hJ : C.corrections<2^w := by
    have h₁ : C.corrections≤C.labels*C.corrections := Nat.le_mul_of_pos_left _ labelsPos
    have h₂ : C.labels*C.corrections≤C.addressSize := Nat.le_mul_of_pos_right _ Tpos
    exact h₁.trans_lt (h₂.trans_lt width)
  have ha := a.isLt.trans width
  have aq := (Nat.div_le_self a.val C.T).trans_lt ha
  obtain ⟨i,j,k⟩ := coordinates C a
  let pos := C.coordinates.symm a
  have ri : pos.1.1.val < 2^w := by
    have h := (Nat.div_le_self _ C.corrections).trans_lt aq
    exact i ▸ h
  have inLabel : (BitVec.ofNat w pos.1.1.val).toNat < (labels C w z).size := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ri]
    exact pos.1.1.isLt
  have loaded := Table.read_entry (labels C w z) (BitVec.ofNat w pos.1.1.val) inLabel
  simp only [labels,Vector.getElem_ofFn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ri] at loaded
  dsimp only
  simp only [code,rowOut,correctionOut,secondaryOut,labelOut,Program.eval,Op.eval,
    PESS.WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),snoc_fresh (n:=n) (k:=5),
    snoc_fresh (n:=n) (k:=6),old_zero,Nat.reduceLT,↓reduceDIte,hinput]
  rw [SignedWord.ofNat_div ha hT,SignedWord.ofNat_div aq hJ,
    SignedWord.ofNat_mod aq hJ,SignedWord.ofNat_mod ha hT]
  rw [← i,← j,← k]
  exact ⟨rfl,rfl,rfl,loaded⟩

theorem code_ops {w n : ℕ} (z : C.First) (a : Fin n) :
    (code C w z a).steps=7 ∧ (code C w z a).capturedRecords=C.labels := by
  constructor
  · rfl
  · simp [code,Program.capturedRecords,Op.capturedRecords,labels]


open QRACMConcreteCorrectionReader CorrectionAccess CountingDigits CountingEncoding

/-- Launch the actual correction traversal directly from the decoded
coordinate of the padded address. -/
def correction {w n : ℕ} (z : C.First) (v addr : Fin n) : UnrankWordFinished.Finished w n :=
  letI := C.modulusNe z
  let address := code C w z addr
  let u := reader ws os z.1.val (old v 7) labelOut correctionOut C.d C.corrections
  ⟨u.out,address.append u.code,u.flag,u.choices⟩

theorem correction_eq {w n : ℕ} (z : C.First) (v addr : Fin n)
    (a : Address C) (target : ℕ) (values : Fin n → BitVec w)
    (ha : values addr=BitVec.ofNat w a.val) (hv : values v=BitVec.ofNat w target)
    (targetBound : target<2^w) (addrBound : C.addressSize<2^w)
    (stateWidth : letI := C.modulusNe z
      BinWordDecoder.width (bin ws os z.1.val C.d (target-(z.2 (C.coordinates.symm a).1.1).val:ℤ))≤w) :
    letI := C.modulusNe z
    let pos := C.coordinates.symm a
    let b := bin ws os z.1.val C.d ((target:ℤ)-(z.2 pos.1.1).val)
    (UnrankWordFinished.decode (correction C z v addr) values).map
      (fun bits => (parseBits (digits ws os z.1.val) bits).map CountingDigits.value) =
        if b.size≤C.corrections then decodePrepared b pos.1.2.val else none := by
  let _ := C.modulusNe z
  let pos := C.coordinates.symm a
  let address := code C w z addr
  have regs := code_correct C z addr a values ha addrBound
  have htarget : address.eval values (old v 7)=BitVec.ofNat w target :=
    (address.eval_prefix values v).trans hv
  have hi : pos.1.2.val<2^w := by
    have mul : C.corrections≤C.labels*C.corrections :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) C.wpos)
    have tt : C.labels*C.corrections≤C.addressSize := Nat.le_mul_of_pos_right _ C.Tpos
    exact pos.1.2.isLt.trans ((mul.trans tt).trans_lt addrBound)
  have he := reader_eq ws os z.1.val (old v 7) labelOut correctionOut C.d C.corrections
    target (z.2 pos.1.1).val pos.1.2.val (address.eval values)
    C.distance (z.2 pos.1.1).isLt stateWidth targetBound hi htarget regs.2.2.2 regs.2.1
  simpa only [UnrankWordFinished.decode,correction,Program.eval_append] using he

theorem correction_ops {w n : ℕ} (z : C.First) (v addr : Fin n) :
    (correction (w:=w) C z v addr).code.steps=7*(2*ws.length+os.length)+23 ∧
    (correction (w:=w) C z v addr).code.capturedRecords=
      C.labels+(3*(2*ws.length+os.length)+2)*(2*modulus ws z.1.val+1) := by
  let _ := C.modulusNe z
  have hs := (code_ops (w:=w) C z addr).1
  have hr := (code_ops (w:=w) C z addr).2
  dsimp only [correction]
  rw [Program.steps_append,Program.capturedRecords_append,reader_steps,reader_records,hs,hr]
  omega

end
end PESS.QRACMConcreteAddressWord
