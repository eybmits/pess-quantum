import Analysis.QRACMConcreteShortPhase
import Analysis.QRACMConcretePartnerWord

/-! Measured partner search on the same captured sorted sample dictionary. -/
namespace PESS.QRACMConcretePartnerPhase

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteReaderWord ResidueFamily
open QRACMConcreteShortPhase QRACMDraw
open TableWordProgram TableWordQuantum SignedWordProgram
open SearchExecution SearchReindex DenseBin DenseAlgorithmLaw QuantumAmplification

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)
variable (sample : Finset (Input ws os))

private theorem width_bound : QRACMConcretePartnerWord.width ws os≤w C z := by
  have lengthBound : ws.length+os.length+2≤w C z := by unfold w wordWidth; omega
  have valueBound : (ws.sum+os.sum).size+2≤w C z := by
    have natBound : ws.sum+os.sum≤wordBudget C z .residue := by unfold wordBudget; omega
    have sizeBound := Nat.size_le_size natBound
    unfold w wordWidth
    omega
  exact max_le lengthBound valueBound

private def filter {w n : ℕ} (limit : ℕ) (flag rank key : Fin n) : Program w n (n+4) :=
  .step (.arithmetic (.const (BitVec.ofNat w limit))) <|
  .step (.arithmetic (.select (old flag 1) (old rank 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old flag 3) (old key 3) (fresh (n:=n) (k:=3) 2 (by decide)))) <|
  .done _

private def rankOut {n : ℕ} : Fin (n+4) := fresh 1 (by decide)
private def keyOut {n : ℕ} : Fin (n+4) := fresh 3 (by decide)

private theorem filter_correct {w n : ℕ} (limit : ℕ) (flag rank key : Fin n) (values : Fin n → BitVec w) :
    let r := (filter limit flag rank key).eval values
    r rankOut=(if (values flag).getLsbD 0 then values rank else BitVec.ofNat w limit) ∧
      r keyOut=(if (values flag).getLsbD 0 then values key else 0) := by
  simp only [filter,rankOut,keyOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),old_zero,Nat.reduceLT,↓reduceDIte,and_self]

private def tailCode {n : ℕ} (addr flag rank key : Fin n) : SignedKeyWordProgram.Code (w C z) n :=
  let m := filter (w:=w C z) (Population ws os) flag rank key
  let seek := QRACMConcretePartnerWord.codeAt ws os sample (rankOut : Fin (n+4)) keyOut
  let pair := m.append seek.code
  let check := gate (w:=w C z) C.addressSize (Fin.castLE pair.le addr) seek.result
  ⟨seek.out+4,pair.append check,lastFlag⟩

def code : SignedKeyWordProgram.Code (w C z) 2 :=
  let D := QRACMConcreteReaderWord.code C z .residue targetReg addrReg
  let tail := tailCode C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key
  ⟨tail.out,D.code.append tail.code,tail.result⟩

def selected : Fin (code C z sample).out × Fin (w C z) :=
  ((code C z sample).result,⟨0,wpos C z⟩)

def phase (target : ℕ) : State (SearchBasis (Address C)) → State (SearchBasis (Address C)) :=
  TableWordPhase.logicalTaggedPhase (code C z sample).code (selected C z sample) (source C z target)

private theorem tail_correct {n : ℕ} (addr flag rank key : Fin n) (vals : Fin n → BitVec (w C z))
    (i : ℕ) (hi : vals addr=BitVec.ofNat (w C z) i) (fit : i<2^w C z)
    (x : Option (Input ws os))
    (cond : i<C.addressSize → (vals flag).getLsbD 0=x.isSome ∧
      ∀ a, x=some a → vals rank=BitVec.ofNat (w C z) a.val ∧ vals key=BitVec.ofNat (w C z) (keyNat ws os a)) :
    let q := tailCode C z sample addr flag rank key
    (q.code.eval vals q.result).getLsbD 0=(decide (i<C.addressSize) &&
      (QRACMConcretePartnerWord.recover ws os sample x).isSome) := by
  let m := filter (w:=w C z) (Population ws os) flag rank key
  let seek := QRACMConcretePartnerWord.codeAt (w:=w C z) ws os sample (rankOut : Fin (n+4)) keyOut
  let pair := m.append seek.code
  have size := (word_width C z .residue 0 (Nat.zero_le _)).2.2.1
  have out := gate_output (wpos C z) C.addressSize (Fin.castLE pair.le addr) seek.result
    (pair.eval vals) i ((pair.eval_prefix vals addr).trans hi) fit size
  simp only [tailCode,Program.eval_append] at out ⊢
  change ((gate C.addressSize (Fin.castLE pair.le addr) seek.result).eval (seek.code.eval (m.eval vals))
    lastFlag).getLsbD 0=_
  change ((gate C.addressSize (Fin.castLE pair.le addr) seek.result).eval (seek.code.eval (m.eval vals))
    lastFlag).getLsbD 0=(decide (i<C.addressSize) && ((seek.code.eval (m.eval vals)) seek.result).getLsbD 0) at out
  rw [out]
  by_cases valid : i<C.addressSize
  · have f := filter_correct (Population ws os) flag rank key vals
    have good := cond valid
    have value1 : m.eval vals rankOut=BitVec.ofNat (w C z) (QRACMConcretePartnerWord.indexInput ws os x) := by
      rw [f.1,good.1]
      cases e : x with
      | none => rfl
      | some a => simpa [e,QRACMConcretePartnerWord.indexInput] using (good.2 a e).1
    have value2 : m.eval vals keyOut=SignedWord.encode (w C z) (QRACMConcretePartnerWord.keyInput ws os x) := by
      rw [f.2,good.1]
      cases e : x with
      | none => rfl
      | some a =>
        simpa [e,QRACMConcretePartnerWord.keyInput,SignedWord.encode,QRACMConcreteTable.key] using (good.2 a e).2
    rw [QRACMConcretePartnerWord.codeAt_output ws os sample (width_bound C z) rankOut keyOut (m.eval vals) x value1 value2]
  · simp [valid]

theorem phase_correct (capEq : C.cap=4*BlockSize ws) (target : Fin (4*BlockSize ws))
    (v : State (SearchBasis (Address C))) :
    phase C z sample target.val v=phaseFlip
      (markWith (rank C) (fun a => (partnerRecover (key ws os) (readResidue C capEq (z,target)) sample a).isSome)) v := by
  unfold phase
  rw [TableWordPhase.logicalTaggedPhase_correct _ _ _ (source_inj C z _) (fun _ => rfl)]
  congr 1
  funext x
  let vals := (source C z target.val x).1
  let D := QRACMConcreteReaderWord.code C z .residue targetReg addrReg
  let r := D.code.eval vals
  have ha : vals addrReg=BitVec.ofNat (w C z) x.1.val := rfl
  have hv : vals targetReg=BitVec.ofNat (w C z) target.val := rfl
  have bound : target.val≤max C.cap (ws.sum+os.sum) := by
    rw [capEq]
    exact target.isLt.le.trans (le_max_left ..)
  have width := x.1.isLt.trans_le (padded_addr_fits C z)
  by_cases valid : x.1.val<C.addressSize
  · let slot : Address C := ⟨x.1.val,valid⟩
    let found := readResidue C capEq (z,target) slot
    have data : (r D.flag).getLsbD 0=found.isSome ∧
        ∀ a, found=some a → r D.rank=BitVec.ofNat (w C z) a.val ∧ r D.key=BitVec.ofNat (w C z) (keyNat ws os a) := by
      unfold found
      rw [← residue_spec]
      exact QRACMConcreteReaderWord.code_correct C z .residue targetReg addrReg slot target.val bound vals ha hv
    have res := tail_correct C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key r x.1.val
      ((D.code.eval_prefix vals addrReg).trans ha) width found (fun _ => data)
    simp only [TableWordPhase.marker,code,selected,Program.eval_append]
    change (((tailCode C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key).code.eval r
      (tailCode C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key).result).getLsbD 0 && decide (x.2=0))=_
    rw [res]
    simp [markWith,rank,finCongr,valid,partnerRecover,QRACMConcretePartnerWord.recover,found,slot]
  · have res := tail_correct C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key r x.1.val
      ((D.code.eval_prefix vals addrReg).trans ha) width none (fun h => False.elim (valid h))
    simp only [TableWordPhase.marker,code,selected,Program.eval_append]
    change (((tailCode C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key).code.eval r
      (tailCode C z sample (Fin.castLE D.code.le addrReg) D.flag D.rank D.key).result).getLsbD 0 && decide (x.2=0))=_
    rw [res]
    simp [markWith,valid]

theorem searchLaw_eq (capEq : C.cap=4*BlockSize ws) (target : Fin (4*BlockSize ws))
    (cap : ℕ) [NeZero cap] :
    let f := fun a => (partnerRecover (key ws os) (readResidue C capEq (z,target)) sample a).isSome
    bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
      (phase C z sample target.val) (rank C) f (phase_correct C z sample capEq target) j.val) =
      DenseAlgorithmLaw.searchLaw f cap := by
  dsimp only
  rw [QRACMNativeRanks.uniform]
  exact TableWordSearch.searchLaw_average ..

theorem resources :
    let b := (searchBank C z .residue).entries.keys.length
    (code C z sample).code.steps≤44*ws.length+22*os.length+93+
      26*(b.log2+1)+26*(sample.card.log2+1) ∧
    (code C z sample).code.capturedRecords=
      C.labels+(3*(2*ws.length+os.length)+2)*(2*CorrectionAccess.modulus ws z.1.1.val+1)+
        b*(b.log2+2)+1+(sample.card*(sample.card.log2+2)+1) := by
  have high := QRACMConcreteReaderWord.steps C z .residue targetReg addrReg
  constructor
  · simp only [code,tailCode,Program.steps_append,filter,gate,Program.steps,QRACMConcretePartnerWord.codeAt_steps]
    omega
  · simp only [code,tailCode,Program.capturedRecords_append,filter,gate,Program.capturedRecords,Op.capturedRecords,
      QRACMConcretePartnerWord.codeAt_records,QRACMConcreteReaderWord.records,Nat.zero_add,Nat.add_zero]

private def tailPrepared {n : ℕ} (prepared : SortedDictionary.Prepared (Input ws os))
    (addr flag rank key : Fin n) : SignedKeyWordProgram.Code (w C z) n :=
  let m := filter (w:=w C z) (Population ws os) flag rank key
  let seek := QRACMConcretePartnerWord.codeAtPrepared ws os prepared (rankOut : Fin (n+4)) keyOut
  let pair := m.append seek.code
  let check := gate (w:=w C z) C.addressSize (Fin.castLE pair.le addr) seek.result
  ⟨seek.out+4,pair.append check,lastFlag⟩

def codePrepared (prepared : SortedDictionary.Prepared (Input ws os)) : SignedKeyWordProgram.Code (w C z) 2 :=
  let D := QRACMConcreteReaderWord.code C z .residue targetReg addrReg
  let tail := tailPrepared C z prepared (Fin.castLE D.code.le addrReg) D.flag D.rank D.key
  ⟨tail.out,D.code.append tail.code,tail.result⟩

theorem codePrepared_eq : codePrepared C z (QRACMConcretePartnerWord.table ws os sample)=code C z sample := rfl

/-- Use the already materialized counted sample row in the coherent phase. -/
def phasePrepared (prepared : SortedDictionary.Prepared (Input ws os)) (target : ℕ) :
    State (SearchBasis (Address C)) → State (SearchBasis (Address C)) :=
  let p := codePrepared C z prepared
  TableWordPhase.logicalTaggedPhase p.code (p.result,⟨0,wpos C z⟩) (source C z target)

theorem phasePrepared_eq (target : ℕ) :
    phasePrepared C z (QRACMConcretePartnerWord.table ws os sample) target=phase C z sample target := rfl

end
end PESS.QRACMConcretePartnerPhase
