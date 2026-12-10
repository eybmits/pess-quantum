import Analysis.QRACMConcreteCorrectionKey

/-! Recompute an exact subset-sum key from its packed binary mask and use
it for ordinary exact or canonical modular validation. No enumerated
table contributes to the check. -/
namespace PESS.QRACMConcreteValidateWord

open TableWordProgram SignedWordProgram PESSProof.Integer
open WordArithmeticProgram (booleanWord)

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

private def popBit {w n : ℕ} (a : ℕ) (rank : Fin n) : Program w n (n+6) :=
  .step (.arithmetic (.const (BitVec.ofNat w 2))) <|
  .step (.arithmetic (.divide (old rank 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.remainder (old rank 2) (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w a))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=5) 2 (by decide))
    (fresh (n:=n) (k:=5) 3 (by decide)) (fresh (n:=n) (k:=5) 4 (by decide)))) <|
  .done _

private def shiftOut {n : ℕ} : Fin (n+6) := fresh 1 (by decide)
private def addendOut {n : ℕ} : Fin (n+6) := fresh 5 (by decide)

private theorem bitsOfCode (b : Bool) (x : List Bool) :
    PaddedDense.code (b::x)/2=PaddedDense.code x ∧ PaddedDense.code (b::x)%2=b.toNat := by
  cases b <;> simp [PaddedDense.code,Nat.add_mul_div_left,Nat.add_mul_mod_self_left]

private theorem pop_value {w n : ℕ} (hw : 1<w) (a : ℕ) (rank : Fin n)
    (values : Fin n → BitVec w) (b : Bool) (x : List Bool)
    (hfit : PaddedDense.code (b::x)<2^w) (h : values rank=BitVec.ofNat w (PaddedDense.code (b::x))) :
    let vals := (popBit a rank).eval values
    vals shiftOut=BitVec.ofNat w (PaddedDense.code x) ∧
      vals addendOut=BitVec.ofNat w (if b then a else 0) := by
  have two : (2:ℕ)<2^w :=
    (Nat.pow_lt_pow_right (by decide : 1<2) hw : (2:ℕ)^1<2^w)
  obtain ⟨ds,ms⟩ := bitsOfCode b x
  simp only [popBit,shiftOut,addendOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),snoc_fresh (n:=n) (k:=5),
    old_zero,Nat.reduceLT,↓reduceDIte,h,SignedWord.ofNat_div hfit two,SignedWord.ofNat_mod hfit two,ds,ms]
  have width : 0<w := by omega
  cases b <;> simp [width]

/-- Linear word-level evaluation of a packed original subset. -/
def keyCode {w n : ℕ} : List ℕ → Fin n → SignedKeyWordProgram.Code w n
  | [], _ => ⟨n+1,.single (.arithmetic (.const 0)),Fin.last n⟩
  | a::as, rank =>
    let scan := popBit (w:=w) a rank
    let tail := keyCode (w:=w) as shiftOut
    let plus := Program.single (.arithmetic (.add (Fin.castLE tail.code.le addendOut) tail.result))
    ⟨tail.out+1,(scan.append tail.code).append plus,Fin.last tail.out⟩

theorem keyCode_correct {w n : ℕ} (hw : 1<w) (ws : List ℕ) (rank : Fin n)
    (values : Fin n → BitVec w) (x : List Bool) (len : x.length=ws.length)
    (fit : PaddedDense.code x<2^w) (h : values rank=BitVec.ofNat w (PaddedDense.code x)) :
    let D := keyCode (w:=w) ws rank
    D.code.eval values D.result=BitVec.ofNat w (selectedSum ws x) := by
  induction ws generalizing n x with
  | nil => simp [keyCode,Program.single,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,selectedSum]
  | cons a ws ih =>
    cases x with
    | nil => simp at len
    | cons b x =>
      let scan := popBit (w:=w) a rank
      let tail := keyCode (w:=w) ws (shiftOut (n:=n))
      let vals := scan.eval values
      let result := tail.code.eval vals
      have hs := pop_value hw a rank values b x fit h
      have fits : PaddedDense.code x<2^w := by
        rw [← (bitsOfCode b x).1]
        exact (Nat.div_le_self ..).trans_lt fit
      have sum : result tail.result=BitVec.ofNat w (selectedSum ws x) :=
        ih shiftOut vals x (Nat.succ.inj len) fits hs.1
      have carry : result (Fin.castLE tail.code.le addendOut)=BitVec.ofNat w (if b then a else 0) :=
        (tail.code.eval_prefix vals addendOut).trans hs.2
      simp only [keyCode,Program.eval_append,Program.single,Program.eval,Op.eval,
        WordArithmeticProgram.Op.eval,Fin.snoc_last]
      change result (Fin.castLE tail.code.le addendOut)+result tail.result=_
      rw [carry,sum,← BitVec.ofNat_add]
      rfl

theorem keyCode_steps {w n : ℕ} (ws : List ℕ) (rank : Fin n) :
    (keyCode (w:=w) ws rank).code.steps=7*ws.length+1 := by
  induction ws generalizing n with
  | nil => rfl
  | cons a ws ih =>
    simp only [keyCode, Program.steps_append, popBit, Program.steps, Program.single,
      List.length_cons,ih]
    omega


theorem keyCode_records {w n : ℕ} (ws : List ℕ) (rank : Fin n) :
    (keyCode (w:=w) ws rank).code.capturedRecords=0 := by
  induction ws generalizing n with
  | nil => rfl
  | cons a ws ih =>
    simp only [keyCode,Program.capturedRecords_append,popBit,Program.capturedRecords,
      Op.capturedRecords,Program.single,ih,zero_add]

private def reduceCode {w n : ℕ} (Q : ℕ) (key : Fin n) : Program w n (n+2) :=
  .step (.arithmetic (.const (BitVec.ofNat w Q))) <|
  .step (.arithmetic (.remainder (old key 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .done _

private def reducedOut {n : ℕ} : Fin (n+2) := fresh 1 (by decide)

private theorem reduce_value {w n : ℕ} (Q : ℕ) (key : Fin n) (values : Fin n → BitVec w)
    (fkey : ℕ) (kh : values key=BitVec.ofNat w fkey) (keyFit : fkey<2^w) (Qfit : Q<2^w) :
    (reduceCode Q key).eval values reducedOut=BitVec.ofNat w (fkey%Q) := by
  simp only [reduceCode,reducedOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    old_zero,Nat.reduceLT,↓reduceDIte,kh,SignedWord.ofNat_mod keyFit Qfit]

private def checkCode {w n : ℕ} (guard computed target : Fin n) : Program w n (n+3) :=
  .step (.arithmetic (.equal computed target)) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old guard 2)
    (fresh (n:=n) (k:=2) 0 (by decide)) (fresh (n:=n) (k:=2) 1 (by decide)))) <|
  .done _

private def checkOut {n : ℕ} : Fin (n+3) := fresh 2 (by decide)

private theorem check_value {w n : ℕ} (hw : 0<w) (guard computed target : Fin n)
    (values : Fin n → BitVec w) (g : Bool) (a b : ℕ)
    (hg : (values guard).getLsbD 0=g) (ha : values computed=BitVec.ofNat w a)
    (hb : values target=BitVec.ofNat w b) (hA : a<2^w) (hB : b<2^w) :
    ((checkCode guard computed target).eval values checkOut).getLsbD 0=(g && decide (a=b)) := by
  simp only [checkCode,checkOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),
    snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    old_zero,Nat.reduceLT,↓reduceDIte,hg,ha,hb,RankRecoveryWordProgram.nat_eq a b hA hB]
  cases g <;> simp [booleanWord_lsb hw]

/-- Retain the previous restore/lookup flag and check the integer sum. -/
def exactCode {w n : ℕ} (key target guard : Fin n) : SignedKeyWordProgram.Code w n :=
  ⟨n+3,checkCode guard key target,checkOut⟩

theorem exact_correct {w n : ℕ} (hw : 0<w) (key target guard : Fin n)
    (values : Fin n → BitVec w) (g : Bool) (k v : ℕ)
    (hg : (values guard).getLsbD 0=g) (hk : values key=BitVec.ofNat w k)
    (hv : values target=BitVec.ofNat w v) (keyFit : k<2^w) (vFit : v<2^w) :
    let D := exactCode (w:=w) key target guard
    (D.code.eval values D.result).getLsbD 0=(g && decide (k=v)) :=
  check_value hw guard key target values g k v hg hk hv keyFit vFit

/-- The guarded padded residue can be checked against the canonical residue
directly. A padding label outside the modulus therefore never survives. -/
def residueCode {w n : ℕ} (Q : ℕ) (key target guard : Fin n) : SignedKeyWordProgram.Code w n :=
  let step := reduceCode (w:=w) Q key
  let gate := checkCode (Fin.castLE step.le guard) reducedOut (Fin.castLE step.le target)
  ⟨(n+2)+3,step.append gate,checkOut⟩

theorem residue_correct {w n : ℕ} (hw : 0<w) (Q : ℕ) (key target guard : Fin n)
    (values : Fin n → BitVec w) (g : Bool) (k v : ℕ)
    (hg : (values guard).getLsbD 0=g) (hk : values key=BitVec.ofNat w k)
    (hv : values target=BitVec.ofNat w v) (keyFit : k<2^w) (vFit : v<2^w) (Qfit : Q<2^w) :
    let D := residueCode (w:=w) Q key target guard
    (D.code.eval values D.result).getLsbD 0=(g && decide (k%Q=v)) := by
  let step := reduceCode (w:=w) Q key
  let vals := step.eval values
  have check := check_value hw (Fin.castLE step.le guard) reducedOut (Fin.castLE step.le target)
    vals g (k%Q) v (by rw [show vals (Fin.castLE step.le guard)=values guard from step.eval_prefix values guard,hg])
    (reduce_value Q key values k hk keyFit Qfit) ((step.eval_prefix values target).trans hv)
    ((Nat.mod_le ..).trans_lt keyFit) vFit
  simpa only [residueCode,Program.eval_append,step,vals] using check


private theorem check_failed {w n : ℕ} (guard computed target : Fin n)
    (values : Fin n → BitVec w) (hg : (values guard).getLsbD 0=false) :
    ((checkCode guard computed target).eval values checkOut).getLsbD 0=false := by
  simp only [checkCode,checkOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),
    snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    old_zero,Nat.reduceLT,↓reduceDIte,hg]
  simp

theorem exact_reject {w n : ℕ} (key target guard : Fin n) (values : Fin n → BitVec w)
    (hg : (values guard).getLsbD 0=false) :
    let D := exactCode (w:=w) key target guard
    (D.code.eval values D.result).getLsbD 0=false :=
  check_failed guard key target values hg

theorem residue_reject {w n : ℕ} (Q : ℕ) (key target guard : Fin n) (values : Fin n → BitVec w)
    (hg : (values guard).getLsbD 0=false) :
    let D := residueCode (w:=w) Q key target guard
    (D.code.eval values D.result).getLsbD 0=false := by
  simp only [residueCode,Program.eval_append]
  apply check_failed
  rwa [Program.eval_prefix]

end PESS.QRACMConcreteValidateWord
