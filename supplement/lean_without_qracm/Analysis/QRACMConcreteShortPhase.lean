import Analysis.QRACMConcreteReaderWord
import Analysis.QRACMConcreteSeed
import PESS.TableWordSearch

/-! The short-draw Grover mark is implemented by the literal fixed-table
word reader. The address-range check is part of the circuit and every
iteration restores the work registers. -/
namespace PESS.QRACMConcreteShortPhase

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteReaderWord ResidueFamily
open TableWordProgram TableWordQuantum SignedWordProgram
open SearchExecution SearchReindex DenseBin DenseAlgorithmLaw QuantumAmplification

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)

abbrev w := wordWidth C z .residue

theorem wpos : 0<w C z := by
  have large := (word_width C z .residue 0 (Nat.zero_le _)).1
  exact Nat.zero_lt_of_lt large

instance : NeZero (w C z) := ⟨(wpos C z).ne'⟩
instance : Nonempty (Address C) := ⟨⟨0,NeZero.pos _⟩⟩

def gate {w n : ℕ} (bound : ℕ) (addr flag : Fin n) : Program w n (n+4) :=
  .step (.arithmetic (.const (BitVec.ofNat w bound))) <|
  .step (.arithmetic (.less (old addr 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=3) 1 (by decide)) (old flag 3)
    (fresh (n:=n) (k:=3) 2 (by decide)))) <|
  .done _

def lastFlag {n : ℕ} : Fin (n+4) := fresh 3 (by decide)

theorem gate_output {w n : ℕ} (hw : 0<w) (bound : ℕ) (addr flag : Fin n)
    (values : Fin n → BitVec w) (i : ℕ) (hi : values addr=BitVec.ofNat w i)
    (fits : i<2^w) (space : bound<2^w) :
    ((gate bound addr flag).eval values lastFlag).getLsbD 0=
      (decide (i<bound) && (values flag).getLsbD 0) := by
  simp only [gate,lastFlag,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),old_zero,Nat.reduceLT,↓reduceDIte,hi,BitVec.ult,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt space,booleanWord_lsb hw]
  by_cases h : i<bound <;> simp [h]

theorem padded_addr_fits :
    searchDimension (Address C)≤2^w C z := by
  let W := w C z
  let b := wordBudget C z .residue
  have big : 0<W := wpos C z
  have step : W-1+1=W := by omega
  have size : b.size≤W-1 := by unfold W w wordWidth b; omega
  have h : C.addressSize≤2^(W-1) := by
    have le : C.addressSize≤b := by unfold b wordBudget; omega
    exact (le.trans (Nat.lt_size_self b).le).trans (Nat.pow_le_pow_right (by decide) size)
  calc
    _ ≤ 2*Fintype.card (Address C) := searchDimension_bounds.2.le
    _ ≤ 2*2^(W-1) := Nat.mul_le_mul_left 2 (by simpa only [Fintype.card_fin] using h)
    _ = _ := by
      calc
        2*2^(W-1) = 2^(W-1+1) := (pow_succ' ..).symm
        _ = 2^W := congrArg (fun e => 2^e) step

def targetReg : Fin 2 := ⟨0,by decide⟩
def addrReg : Fin 2 := ⟨1,by decide⟩

def code : SignedKeyWordProgram.Code (w C z) 2 :=
  let D := QRACMConcreteReaderWord.code C z .residue targetReg addrReg
  let q := gate C.addressSize (Fin.castLE D.code.le addrReg) D.flag
  ⟨D.out+4,D.code.append q,lastFlag⟩

def source (target : ℕ) (x : SearchBasis (Address C)) : Frame (w C z) 2 1 (Fin 4 × Unit) :=
  (fun i => if i=targetReg then BitVec.ofNat (w C z) target
    else BitVec.ofNat (w C z) x.1.val, (0,(x.2,())))

theorem source_inj (target : ℕ) : Function.Injective (source C z target) := by
  intro x y he
  apply Prod.ext
  · have rx := congrArg (fun r : Frame (w C z) 2 1 (Fin 4 × Unit) => r.1 addrReg) he
    have rx : BitVec.ofNat (w C z) x.1.val=BitVec.ofNat (w C z) y.1.val := rx
    apply Fin.ext
    have hx := x.1.isLt.trans_le (padded_addr_fits C z)
    have hy := y.1.isLt.trans_le (padded_addr_fits C z)
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg BitVec.toNat rx
  · exact congrArg (fun r : Frame (w C z) 2 1 (Fin 4 × Unit) => r.2.2.1) he

def selected : Fin (code C z).out × Fin (w C z) :=
  ((code C z).result,⟨0,wpos C z⟩)

def rank : Address C ≃ Fin (Fintype.card (Address C)) := finCongr (Fintype.card_fin C.addressSize).symm

def phase (target : ℕ) : State (SearchBasis (Address C)) → State (SearchBasis (Address C)) :=
  TableWordPhase.logicalTaggedPhase (code C z).code (selected C z) (source C z target)

theorem phase_correct (capEq : C.cap=4*BlockSize ws) (target : Fin (4*BlockSize ws))
    (v : State (SearchBasis (Address C))) :
    phase C z target.val v=phaseFlip
      (markWith (rank C) (fun a => (readResidue C capEq (z,target) a).isSome)) v := by
  unfold phase
  rw [TableWordPhase.logicalTaggedPhase_correct _ _ _ (source_inj C z _) (fun _ => rfl)]
  congr 1
  funext x
  let values := (source C z target.val x).1
  let D := QRACMConcreteReaderWord.code C z .residue targetReg addrReg
  have ha : values addrReg=BitVec.ofNat (w C z) x.1.val := rfl
  have hv : values targetReg=BitVec.ofNat (w C z) target.val := rfl
  have bound : target.val≤max C.cap (ws.sum+os.sum) := by
    rw [capEq]
    exact target.isLt.le.trans (le_max_left ..)
  have size := (word_width C z .residue target.val bound).2.2.1
  have hx := x.1.isLt.trans_le (padded_addr_fits C z)
  have out := gate_output (wpos C z) C.addressSize (Fin.castLE D.code.le addrReg) D.flag
    (D.code.eval values) x.1.val ((D.code.eval_prefix values addrReg).trans ha) hx size
  simp only [TableWordPhase.marker,code,selected,Program.eval_append]
  change (((gate C.addressSize (Fin.castLE D.code.le addrReg) D.flag).eval (D.code.eval values)
      lastFlag).getLsbD 0 && decide (x.2=0))=_
  rw [out]
  unfold markWith
  simp only [Fintype.card_fin]
  by_cases valid : x.1.val<C.addressSize
  · have h := QRACMConcreteReaderWord.code_correct C z .residue targetReg addrReg ⟨x.1.val,valid⟩
      target.val bound values ha hv
    have marked : ((D.code.eval values) D.flag).getLsbD 0=
        (readResidue C capEq (z,target) ⟨x.1.val,valid⟩).isSome :=
      h.1.trans (congrArg Option.isSome (residue_spec C capEq z target ⟨x.1.val,valid⟩))
    simp [valid,marked,rank,finCongr]
  · simp [valid]

/-- Born outcomes from the physical short-query phase and native uniform
iteration ticket are the same capped law used by the far-bin proof. -/
theorem searchLaw_eq (capEq : C.cap=4*BlockSize ws) (target : Fin (4*BlockSize ws))
    (cap : ℕ) [NeZero cap] :
    bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
      (phase C z target.val) (rank C) (fun a => (readResidue C capEq (z,target) a).isSome)
      (phase_correct C z capEq target) j.val) =
      DenseAlgorithmLaw.searchLaw (fun a => (readResidue C capEq (z,target) a).isSome) cap := by
  rw [QRACMNativeRanks.uniform]
  exact TableWordSearch.searchLaw_average ..

end
end PESS.QRACMConcreteShortPhase
