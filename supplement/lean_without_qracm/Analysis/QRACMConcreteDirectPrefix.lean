import Analysis.QRACMConcretePayload
import Analysis.QRACMConcreteValidateWord
import PESS.TableWordSearch

/-! Numerical initialization of the direct-search product basis. -/
namespace PESS.QRACMConcreteDirectPrefix

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteValidateWord ResidueFamily
open TableWordProgram TableWordQuantum SignedWordProgram
open SearchExecution SearchReindex

set_option maxHeartbeats 1500000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)

abbrev Domain := Input ws os × Address C
abbrev w := wordWidth C z .exact

instance : Nonempty (Domain C) := ⟨⟨⟨0,by unfold Population; positivity⟩,⟨0,NeZero.pos _⟩⟩⟩

private theorem card_domain : Fintype.card (Domain C)=Population ws os*C.addressSize := by
  simp

def rank : Domain C ≃ Fin (Fintype.card (Domain C)) := finProdFinEquiv.trans (finCongr (card_domain C).symm)

theorem rank_val (x : Domain C) : (rank C x).val=x.2.val+C.addressSize*x.1.val := rfl

theorem unrank (i : Fin (Fintype.card (Domain C))) :
    ((rank C).symm i).1.val=i.val/C.addressSize ∧
      ((rank C).symm i).2.val=i.val%C.addressSize := ⟨rfl,rfl⟩

theorem width_pos : 0<w C z := by
  have h := (word_width C z .exact 0 (Nat.zero_le _)).1
  exact Nat.zero_lt_of_lt h

instance : NeZero (w C z) := ⟨(width_pos C z).ne'⟩

theorem padded_fits : searchDimension (Domain C)≤2^w C z := by
  let width := w C z
  let budget := wordBudget C z .exact
  let n := ws.length+os.length
  have addr : C.addressSize≤budget := by unfold budget wordBudget; omega
  have widthLe : 1+n+budget.size≤width := by unfold width w wordWidth n budget; omega
  calc
    searchDimension (Domain C) ≤ 2*Fintype.card (Domain C) := searchDimension_bounds.2.le
    _ = 2^(1+n)*C.addressSize := by
      rw [card_domain]
      change 2*(2^n*C.addressSize)=2^(1+n)*C.addressSize
      rw [show (2:ℕ)^(1+n)=2*2^n by rw [Nat.add_comm,pow_succ'] ]
      exact (Nat.mul_assoc ..).symm
    _ ≤ 2^(1+n)*2^budget.size := Nat.mul_le_mul_left _ (addr.trans (Nat.lt_size_self budget).le)
    _ = 2^(1+n+budget.size) := (pow_add ..).symm
    _ ≤ 2^width := Nat.pow_le_pow_right (by decide) widthLe

def decode {w n : ℕ} (addressSize : ℕ) (point : Fin n) : Program w n (n+3) :=
  .step (.arithmetic (.const (BitVec.ofNat w addressSize))) <|
  .step (.arithmetic (.divide (old point 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.remainder (old point 2) (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .done _

def inputOut {n : ℕ} : Fin (n+3) := fresh 1 (by decide)
def addrOut {n : ℕ} : Fin (n+3) := fresh 2 (by decide)

theorem decode_correct {w n : ℕ} (addressSize i : ℕ) (point : Fin n)
    (values : Fin n → BitVec w) (h : values point=BitVec.ofNat w i)
    (fits : i<2^w) (sizeFits : addressSize<2^w) :
    let r := (decode addressSize point).eval values
    r inputOut=BitVec.ofNat w (i/addressSize) ∧ r addrOut=BitVec.ofNat w (i%addressSize) := by
  simp only [decode,inputOut,addrOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),
    snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),old_zero,Nat.reduceLT,↓reduceDIte,h,
    SignedWord.ofNat_div fits sizeFits,SignedWord.ofNat_mod fits sizeFits,and_self]

end
end PESS.QRACMConcreteDirectPrefix
