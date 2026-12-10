import Analysis.QRACMConcreteCorrectionKey

/-! Restore the original binary block from pivot bits and signed correction
bits. The checked word program preserves the validity flag, including
incompatible signs, and packs the same little-endian mask as the bounded
reader. -/
namespace PESS.QRACMConcreteRestoreWord

open DictionaryWords PESSProof.Dictionary TableWordProgram SignedWordProgram
open WordArithmeticProgram (booleanWord)

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

structure Inputs (n : ℕ) where
  pivot : Fin n
  high : Fin n
  low : Fin n

def Inputs.lift {n m : ℕ} (h : n≤m) (a : Inputs n) : Inputs m :=
  ⟨Fin.castLE h a.pivot,Fin.castLE h a.high,Fin.castLE h a.low⟩

def highChoice : Sign → Bool
  | .minus => false
  | _ => true

def lowChoice : Sign → Bool
  | .plus => false
  | _ => true

private def bitOK (b : Bool) : Sign → Bool
  | .zero => true
  | .plus => !b
  | .minus => b

private def correctedBit (b : Bool) : Sign → Bool
  | .zero => b
  | .plus => true
  | .minus => false

def inputEquals {w n : ℕ} (values : Fin n → BitVec w) (a : Inputs n) (data : Bool × Sign) : Prop :=
  (values a.pivot).getLsbD 0=data.1 ∧
  (values a.high).getLsbD 0=highChoice data.2 ∧
  (values a.low).getLsbD 0=lowChoice data.2

private theorem restore_cons (b : Bool) (s : Sign) (bs : List Bool) (ss : List Sign) :
    restore (b::bs) (s::ss)=
      if bitOK b s then (restore bs ss).map ((correctedBit b s)::·) else none := by
  cases b <;> cases s <;> rfl

private def digitCode {w n : ℕ} (a : Inputs n) : Program w n (n+9) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.const 1)) <|
  .step (.arithmetic (.select (old a.pivot 2)
    (fresh (n:=n) (k:=2) 0 (by decide)) (fresh (n:=n) (k:=2) 1 (by decide)))) <|
  .step (.arithmetic (.select (old a.pivot 3)
    (fresh (n:=n) (k:=3) 1 (by decide)) (fresh (n:=n) (k:=3) 0 (by decide)))) <|
  .step (.arithmetic (.select (old a.low 4)
    (fresh (n:=n) (k:=4) 1 (by decide)) (fresh (n:=n) (k:=4) 2 (by decide)))) <|
  .step (.arithmetic (.select (old a.low 5)
    (fresh (n:=n) (k:=5) 3 (by decide)) (fresh (n:=n) (k:=5) 0 (by decide)))) <|
  .step (.arithmetic (.select (old a.high 6)
    (fresh (n:=n) (k:=6) 4 (by decide)) (fresh (n:=n) (k:=6) 5 (by decide)))) <|
  .step (.arithmetic (.select (old a.low 7)
    (fresh (n:=n) (k:=7) 3 (by decide)) (fresh (n:=n) (k:=7) 1 (by decide)))) <|
  .step (.arithmetic (.select (old a.high 8)
    (fresh (n:=n) (k:=8) 7 (by decide)) (fresh (n:=n) (k:=8) 0 (by decide)))) <|
  .done _

private def digitOk {n : ℕ} : Fin (n+9) := fresh 6 (by decide)
private def digitBit {n : ℕ} : Fin (n+9) := fresh 8 (by decide)

private theorem digit_value {w n : ℕ} (a : Inputs n) (values : Fin n → BitVec w)
    (b : Bool) (s : Sign) (input : inputEquals values a (b,s)) :
    let vals := (digitCode a).eval values
    vals digitOk=booleanWord w (bitOK b s) ∧ vals digitBit=booleanWord w (correctedBit b s) := by
  obtain ⟨hp,hh,hl⟩ := input
  change (values a.pivot).getLsbD 0=b at hp
  change (values a.high).getLsbD 0=highChoice s at hh
  change (values a.low).getLsbD 0=lowChoice s at hl
  simp only [digitCode,digitOk,digitBit,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_old (n:=n) (k:=3),snoc_old (n:=n) (k:=4),snoc_old (n:=n) (k:=5),
    snoc_old (n:=n) (k:=6),snoc_old (n:=n) (k:=7),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),snoc_fresh (n:=n) (k:=5),
    snoc_fresh (n:=n) (k:=6),snoc_fresh (n:=n) (k:=7),snoc_fresh (n:=n) (k:=8),
    old_zero,Nat.reduceLT,↓reduceDIte,hp,hh,hl]
  cases b <;> cases s <;> simp [highChoice,lowChoice,bitOK,correctedBit,booleanWord]

private def joinCode {w n : ℕ} (tailOk tailWord headOk headBit : Fin n) : Program w n (n+4) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old headOk 1) (old tailOk 1)
    (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.add (old tailWord 2) (old tailWord 2))) <|
  .step (.arithmetic (.add (old headBit 3) (fresh (n:=n) (k:=3) 2 (by decide)))) <|
  .done _

private def joinOk {n : ℕ} : Fin (n+4) := fresh 1 (by decide)
private def joinWord {n : ℕ} : Fin (n+4) := fresh 3 (by decide)

private theorem join_value {w n : ℕ} (tailOk tailWord headOk headBit : Fin n)
    (values : Fin n → BitVec w) :
    let vals := (joinCode tailOk tailWord headOk headBit).eval values
    vals joinOk=(if (values headOk).getLsbD 0 then values tailOk else 0) ∧
    vals joinWord=values headBit+(values tailWord+values tailWord) := by
  simp only [joinCode,joinOk,joinWord,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),old_zero,Nat.reduceLT,↓reduceDIte,and_self]

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  ok : Fin out
  word : Fin out

def code {w n : ℕ} : List (Inputs n) → Code w n
  | [] => ⟨n+2,.step (.arithmetic (.const 1)) <| .step (.arithmetic (.const 0)) <| .done _,
      fresh 0 (by decide),fresh 1 (by decide)⟩
  | a::as =>
    let tail := code as
    let mid := digitCode (a.lift tail.code.le)
    let merged := joinCode (Fin.castLE mid.le tail.ok) (Fin.castLE mid.le tail.word) digitOk digitBit
    ⟨(tail.out+9)+4,(tail.code.append mid).append merged,joinOk,joinWord⟩

private theorem lifted_match {w n m : ℕ} (p : Program w n m) (values : Fin n → BitVec w)
    (a : Inputs n) (x : Bool × Sign) :
    inputEquals (p.eval values) (a.lift p.le) x ↔ inputEquals values a x := by
  simp only [inputEquals,Inputs.lift,Program.eval_prefix]

/-- Every returned packed word is exactly the original restored mask. Its
flag separately agrees with all coordinate checks. -/
theorem code_correct {w n : ℕ} (hw : 0<w) (as : List (Inputs n)) (data : List (Bool × Sign))
    (values : Fin n → BitVec w) (input : List.Forall₂ (inputEquals values) as data) :
    let R := code (w:=w) as
    let vals := R.code.eval values
    let result := restore (data.map Prod.fst) (data.map Prod.snd)
    (vals R.ok).getLsbD 0=result.isSome ∧
      ∀ x, result=some x → vals R.word=BitVec.ofNat w (PaddedDense.code x) := by
  induction input with
  | nil =>
    simp [code,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,restore,PaddedDense.code,
      snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),hw]
  | @cons a x as data hm ht ih =>
    obtain ⟨b,s⟩ := x
    let tail := code (w:=w) as
    let a' := a.lift tail.code.le
    let tv := tail.code.eval values
    let middle := digitCode (w:=w) a'
    let mv := middle.eval tv
    have hu := (lifted_match tail.code values a (b,s)).mpr hm
    have digit := digit_value a' tv b s hu
    change mv digitOk=booleanWord w (bitOK b s) ∧ mv digitBit=booleanWord w (correctedBit b s) at digit
    have chk : mv (Fin.castLE middle.le tail.ok)=tv tail.ok := middle.eval_prefix tv tail.ok
    have num : mv (Fin.castLE middle.le tail.word)=tv tail.word := middle.eval_prefix tv tail.word
    have step := join_value (Fin.castLE middle.le tail.ok) (Fin.castLE middle.le tail.word) digitOk digitBit mv
    dsimp only at step
    rcases step with ⟨flag,word⟩
    rw [digit.1,booleanWord_lsb hw,chk] at flag
    rw [digit.2,num] at word
    simp only [code,Program.eval_append,List.map_cons,restore_cons]
    change ((joinCode (Fin.castLE middle.le tail.ok) (Fin.castLE middle.le tail.word)
      digitOk digitBit).eval mv joinOk).getLsbD 0 = _ ∧
      ∀ x, _ → (joinCode (Fin.castLE middle.le tail.ok) (Fin.castLE middle.le tail.word)
        digitOk digitBit).eval mv joinWord=BitVec.ofNat w (PaddedDense.code x)
    rw [flag,word]
    split
    · refine ⟨by simpa using ih.1,?_⟩
      intro x hx
      obtain ⟨rest,hrest,e⟩ := Option.map_eq_some_iff.mp hx
      subst x
      have tailWord : tv tail.word=BitVec.ofNat w (PaddedDense.code rest) := ih.2 _ hrest
      rw [tailWord]
      cases correctedBit b s <;> simp [booleanWord,PaddedDense.code,BitVec.ofNat_add,two_mul]
    · simp

theorem steps {w n : ℕ} (xs : List (Inputs n)) :
    (code (w:=w) xs).code.steps=13*xs.length+2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [code,Program.steps_append,digitCode,joinCode,Program.steps,List.length_cons,ih]
    omega

theorem records {w n : ℕ} (xs : List (Inputs n)) :
    (code (w:=w) xs).code.capturedRecords=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [code,Program.capturedRecords_append,digitCode,joinCode,Program.capturedRecords,
      Op.capturedRecords,ih,zero_add]

end PESS.QRACMConcreteRestoreWord
