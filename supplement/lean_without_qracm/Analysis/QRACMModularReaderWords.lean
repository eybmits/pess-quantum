import Analysis.QRACMConcreteValidateWord

/-! Address arithmetic and both rejection tests for modular measured recovery.
The guard discards padded addresses, unattainable lifts and the first mask
when searching for the second witness. -/
namespace PESS.QRACMModularReaderWords
open TableWordProgram SignedWordProgram
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def head {w n : ℕ} (a : Fin n) (slots stride q residue span total : ℕ) : Program w n (n+13) :=
  .step (.arithmetic (.const (BitVec.ofNat w slots))) <|
  .step (.arithmetic (.divide (old a 1) (fresh (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.remainder (old a 2) (fresh (k:=2) 0 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w stride))) <|
  .step (.arithmetic (.multiply (fresh (k:=4) 2 (by decide)) (fresh (k:=4) 3 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w q))) <|
  .step (.arithmetic (.multiply (fresh (k:=6) 1 (by decide)) (fresh (k:=6) 5 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w residue))) <|
  .step (.arithmetic (.add (fresh (k:=8) 7 (by decide)) (fresh (k:=8) 6 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w span))) <|
  .step (.arithmetic (.less (fresh (k:=10) 9 (by decide)) (fresh (k:=10) 8 (by decide)))) <|
  .step (.arithmetic (.const (BitVec.ofNat w total))) <|
  .step (.arithmetic (.less (old a 12) (fresh (k:=12) 11 (by decide)))) <|
  .done _

def ptr {n : ℕ} : Fin (n+13) := fresh 4 (by decide)
def target {n : ℕ} : Fin (n+13) := fresh 8 (by decide)
def tooHigh {n : ℕ} : Fin (n+13) := fresh 10 (by decide)
def validAddr {n : ℕ} : Fin (n+13) := fresh 12 (by decide)

theorem head_correct {w n : ℕ} (a : Fin n) (s t q v S N i : ℕ) (u : Fin n → BitVec w)
    (hu : u a=BitVec.ofNat w i) (hs : s<2^w) (hi : i<2^w) (hN : N<2^w)
    (hS : S<2^w) (hw : 0<w) :
    let k := v+(i/s)*q
    let r := (head a s t q v S N).eval u
    (r validAddr).getLsbD 0=decide (i<N) ∧ r ptr=BitVec.ofNat w ((i%s)*t) ∧
      r target=BitVec.ofNat w k ∧ (k<2^w → (r tooHigh).getLsbD 0=decide (S<k)) := by
  intro k r
  simp only [r,head,ptr,target,tooHigh,validAddr,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0), snoc_old (n:=n) (k:=1), snoc_old (n:=n) (k:=2),
    snoc_old (n:=n) (k:=3), snoc_old (n:=n) (k:=4), snoc_old (n:=n) (k:=5),
    snoc_old (n:=n) (k:=6), snoc_old (n:=n) (k:=7), snoc_old (n:=n) (k:=8),
    snoc_old (n:=n) (k:=9), snoc_old (n:=n) (k:=10), snoc_old (n:=n) (k:=11),
    snoc_fresh (n:=n) (k:=0), snoc_fresh (n:=n) (k:=1), snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3), snoc_fresh (n:=n) (k:=4), snoc_fresh (n:=n) (k:=5),
    snoc_fresh (n:=n) (k:=6), snoc_fresh (n:=n) (k:=7), snoc_fresh (n:=n) (k:=8),
    snoc_fresh (n:=n) (k:=9), snoc_fresh (n:=n) (k:=10), snoc_fresh (n:=n) (k:=11),
    snoc_fresh (n:=n) (k:=12), old_zero,Nat.reduceLT,↓reduceDIte,hu,
    SignedWord.ofNat_div hi hs,SignedWord.ofNat_mod hi hs,←BitVec.ofNat_mul,←BitVec.ofNat_add,
    booleanWord_lsb hw,BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hN,
    Nat.mod_eq_of_lt hS,k]
  refine ⟨trivial,trivial,trivial,?_⟩
  intro fit
  rw [Nat.mod_eq_of_lt fit]

def tailCode {w n : ℕ} (ok data high legal : Fin n) (skip : ℕ) : Program w n (n+6) :=
  .step (.arithmetic (.const (BitVec.ofNat w skip))) <|
  .step (.arithmetic (.equal (old data 1) (fresh (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (k:=3) 1 (by decide)) (fresh (k:=3) 2 (by decide)) (old ok 3))) <|
  .step (.arithmetic (.select (old high 4) (fresh (k:=4) 2 (by decide)) (fresh (k:=4) 3 (by decide)))) <|
  .step (.arithmetic (.select (old legal 5) (fresh (k:=5) 4 (by decide)) (fresh (k:=5) 2 (by decide)))) <|
  .done _

def out {n : ℕ} : Fin (n+6) := fresh 5 (by decide)

theorem tail_correct {w n : ℕ} (hw : 0<w) (ok data high legal : Fin n) (skip : ℕ)
    (u : Fin n → BitVec w) :
    (((tailCode ok data high legal skip).eval u) out).getLsbD 0 =
      ((u legal).getLsbD 0 && !(u high).getLsbD 0 && (u ok).getLsbD 0 &&
        !(u data == BitVec.ofNat w skip)) := by
  simp only [tailCode,out,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,snoc_old (n:=n) (k:=0), snoc_old (n:=n) (k:=1), snoc_old (n:=n) (k:=2),
    snoc_old (n:=n) (k:=3), snoc_old (n:=n) (k:=4),
    snoc_fresh (n:=n) (k:=0), snoc_fresh (n:=n) (k:=1), snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3), snoc_fresh (n:=n) (k:=4), snoc_fresh (n:=n) (k:=5),
    old_zero,Nat.reduceLT,↓reduceDIte,booleanWord_lsb hw]
  cases (u legal).getLsbD 0 <;> cases (u high).getLsbD 0 <;>
    cases (u data == BitVec.ofNat w skip) <;> simp

end PESS.QRACMModularReaderWords
