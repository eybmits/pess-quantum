import Analysis.QRACMPreparedMarkerLookup
import Analysis.QRACMConcreteExactSetup

/-! Counted immutable array setup for the prepared modular half marker.
The array comes from its actual bounded ordered half rows. -/
namespace PESS.QRACMPreparedCaptureSetup

open QRACMPrepared PivotAccess WindowCappedPivot TableWordProgram
open QRACMConcretePivotRows

set_option maxHeartbeats 1500000

noncomputable section

variable (ws : List ℕ) (d : ℕ) (z : Settings ws d)

def work : ℕ := QRACMConcreteOrderedCapture.setupWork ws.sum (halfRows ws d z)

/-- The extra capture pass charges each retained pivot mask and slot. -/
theorem work_bound : work ws d z≤
    (3*ws.length+10)*((4000*SmallSchedule.w ws d)*pivotCap ws.length d (SmallSchedule.w ws d))+
      2*(4000*SmallSchedule.w ws d)+2 := by
  let _ := halfEmptyPrime_ne ws d z
  apply QRACMConcreteOrderedCapture.setup_bound ws.sum (halfRows ws d z)
    (pivot_range ws z.1.val d (SmallSchedule.w ws d) z.2) ws.length
    (pivotCap ws.length d (SmallSchedule.w ws d))
  · intro i k x hit
    exact (halfPivotMask_length ws d z i k x hit).le
  · intro i
    exact (QRACMConcretePivotWord.pivot_row_size ws _).trans (enumeration_cap ..)

/-- The marker with the ordered capture implementation. No intermediate
packed key search tree is needed to build its immutable arrays. -/
def code {q w n : ℕ} [NeZero q] (r lift row rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code (w:=w) ws [] d (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := QRACMConcreteOrderedCapture.code ws.sum (halfRows ws d z)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  ⟨p.out,(c.code.append k.code).append p.code,p.result⟩

theorem code_eq {q w n : ℕ} [NeZero q] (r lift row rank : Fin n) :
    code (w:=w) (q:=q) ws d z r lift row rank=halfPivotCode (w:=w) (q:=q) ws d z r lift row rank := by
  let _ := halfEmptyPrime_ne ws d z
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code (w:=w) ws [] d (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := c.code.append k.code
  have same := QRACMConcreteOrderedCapture.code_eq (w:=w) ws.sum (halfRows ws d z)
    (pivot_range ws z.1.val d (SmallSchedule.w ws d) z.2)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  exact congrArg (fun tail : SignedKeyWordProgram.Code w k.out =>
    (⟨tail.out,p.append tail.code,tail.result⟩:SignedKeyWordProgram.Code w n)) same

def masks (i : Fin (4000*SmallSchedule.w ws d)) : List Mask :=
  letI := halfEmptyPrime_ne ws d z
  enumerate (pivotBins ws z.1.val (z.2 i)) (pivotCap ws.length d (SmallSchedule.w ws d))

/-- Use counted exact trie preparation from the bounded enumerations as
well as the counted sparse capture pass. -/
def codeFromMasks {q w n : ℕ} [NeZero q] (r lift row rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code (w:=w) ws [] d (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := QRACMConcreteExactSetup.codeRows ws (masks ws d z)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  ⟨p.out,(c.code.append k.code).append p.code,p.result⟩

theorem codeFromMasks_eq {q w n : ℕ} [NeZero q] (r lift row rank : Fin n) :
    codeFromMasks (w:=w) (q:=q) ws d z r lift row rank=halfPivotCode (w:=w) (q:=q) ws d z r lift row rank := by
  let _ := halfEmptyPrime_ne ws d z
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code (w:=w) ws [] d (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := c.code.append k.code
  have same := QRACMConcreteExactSetup.codeRows_eq (w:=w) ws (masks ws d z)
    (pivot_range ws z.1.val d (SmallSchedule.w ws d) z.2)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  exact congrArg (fun tail : SignedKeyWordProgram.Code w k.out =>
    (⟨tail.out,p.append tail.code,tail.result⟩:SignedKeyWordProgram.Code w n)) same

def physicalWork : ℕ := QRACMConcreteExactSetup.primaryWork ws (masks ws d z)+work ws d z

theorem physical_work_bound :
    let t := 4000*SmallSchedule.w ws d
    let b := pivotCap ws.length d (SmallSchedule.w ws d)
    physicalWork ws d z≤t*((8*ws.length+2*ws.sum.size+5*(b.log2+1)+31)*b+ws.length+ws.sum.size+6)+2 := by
  let _ := halfEmptyPrime_ne ws d z
  let b := pivotCap ws.length d (SmallSchedule.w ws d)
  let t := 4000*SmallSchedule.w ws d
  have hp := (SmallSchedule.pr ws d z.1.val z.1.property).pos
  have shape (i : Fin t) (x : Mask) (hx : x∈masks ws d z i) : x.length≤ws.length :=
    ((enumerate_iff ws z.1.val hp (z.2 i) b x).mp hx).2.1.le
  have counts (i : Fin t) : (masks ws d z i).length≤b := enumeration_cap (pivotBins ws z.1.val (z.2 i)) b
  have p := QRACMConcreteExactSetup.primary_work ws (masks ws d z) b shape counts
  have c := work_bound ws d z
  unfold physicalWork
  apply (Nat.add_le_add p c).trans_eq
  change t*((5*ws.length+2*ws.sum.size+5*(b.log2+1)+21)*b+ws.length+ws.sum.size+4)+
    ((3*ws.length+10)*(t*b)+2*t+2)=_
  ring

end
end PESS.QRACMPreparedCaptureSetup
