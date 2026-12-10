import Analysis.QRACMConcreteCorrectionBits
import Analysis.QRACMConcreteMaskPack
import Analysis.QRACMPreparedPivotBits

/-! Assemble a checked original mask from the sparse pivot payload and
correction choice words. The guard keeps failed queries from becoming
successful through bit decoding or output validation. -/
namespace PESS.QRACMConcreteReconstruct

open QRACMPrepared QRACMConcreteCorrectionBits QRACMConcreteRestoreWord
open QRACMConcreteMaskPack QRACMConcretePivotWord
open TableWordProgram SignedWordProgram PESSProof.Dictionary DictionaryWords CountingEncoding

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

private def gate {w n : ℕ} (correction payload restored : Fin n) : Program w n (n+4) :=
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.equal (old payload 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=2) 1 (by decide))
    (fresh (n:=n) (k:=2) 0 (by decide)) (old restored 2))) <|
  .step (.arithmetic (.select (old correction 3)
    (fresh (n:=n) (k:=3) 2 (by decide)) (fresh (n:=n) (k:=3) 0 (by decide)))) <|
  .done _

private def flagOut {n : ℕ} : Fin (n+4) := fresh 3 (by decide)

private theorem gate_flag {w n : ℕ} (hw : 0<w) (correction payload restored : Fin n)
    (values : Fin n → BitVec w) :
    ((gate correction payload restored).eval values flagOut).getLsbD 0 =
      ((values correction).getLsbD 0 && !(values payload == 0) && (values restored).getLsbD 0) := by
  simp only [gate,flagOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),old_zero,Nat.reduceLT,↓reduceDIte,booleanWord_lsb hw]
  cases (values correction).getLsbD 0 <;> cases values payload == 0 <;> simp

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  ok : Fin out
  word : Fin out

private def patchData {w n : ℕ} (h : ℕ) (pivot : Fin n) (choices : List (Fin n)) :
    Code w n :=
  let p := packedPivotBits (w:=w) pivot h
  let refs := choices.map (Fin.castLE p.code.le)
  let d := QRACMConcreteRestoreWord.code (w:=w) (restoreInputs p.refs refs)
  ⟨d.out,p.code.append d.code,d.ok,d.word⟩

private def patch {w n : ℕ} (h : ℕ) (correction pivot : Fin n)
    (choices : List (Fin n)) : Code w n :=
  let p := patchData (w:=w) h pivot choices
  let gate := gate (w:=w) (Fin.castLE p.code.le correction) (Fin.castLE p.code.le pivot) p.ok
  ⟨p.out+4,p.code.append gate,flagOut,Fin.castLE gate.le p.word⟩

def code {w n : ℕ} (h : ℕ) (correction pivot : Fin n) (choices : List (Fin n)) : Code w n :=
  let p := patch (w:=w) h correction pivot choices
  let v := outsideCode (w:=w) ((choices.drop (2*h)).map (Fin.castLE p.code.le))
  let j := joinCode (w:=w) h (Fin.castLE v.code.le p.word) v.result
  ⟨j.out,(p.code.append v.code).append j.code,Fin.castLE j.code.le (Fin.castLE v.code.le p.ok),j.result⟩

private theorem patch_flag {w n : ℕ} (hw : 0<w) (h : ℕ) (correction pivot : Fin n)
    (choices : List (Fin n)) (values : Fin n → BitVec w) :
    let p := patchData (w:=w) h pivot choices
    let r := patch (w:=w) h correction pivot choices
    ((r.code.eval values) r.ok).getLsbD 0=
      ((values correction).getLsbD 0 && !(values pivot == 0) && ((p.code.eval values) p.ok).getLsbD 0) := by
  simp only [patch,Program.eval_append,gate_flag hw,Program.eval_prefix]

theorem code_failed {w n : ℕ} (hw : 0<w) (h : ℕ) (correction pivot : Fin n)
    (choices : List (Fin n)) (values : Fin n → BitVec w)
    (failed : (values correction).getLsbD 0=false ∨ values pivot=0) :
    let D := code (w:=w) h correction pivot choices
    ((D.code.eval values) D.ok).getLsbD 0=false := by
  simp only [code,Program.eval_append,Program.eval_prefix,patch_flag hw]
  rcases failed with he|he <;> simp [he]

private theorem choiceWord_drop (s : List Sign) (y : List Bool) :
    (choiceWord s y).drop (2*s.length)=y := by
  have h : (s.flatMap signBits).length=2*s.length := by
    induction s with
    | nil => rfl
    | cons a as ih => simp [signBits,ih,List.flatMap_cons,encodeBits_length,Nat.mul_succ,Nat.add_comm]
  unfold choiceWord
  rw [← h,List.drop_left']
  rfl

/-- For a retained pivot and correction rank, the word program restores
the exact joined subset. Invalid sign combinations clear the same flag. -/
theorem code_correct {w n : ℕ} (hw : 0<w) (h : ℕ) (correction payload : Fin n)
    (choices : List (Fin n)) (values : Fin n → BitVec w)
    (pivot : List Bool) (signs : List Sign) (outside : List Bool)
    (hx : pivot.length=h) (hs : signs.length=h)
    (fit : h<w) (htwo : 2<2^w)
    (flag : (values correction).getLsbD 0=true)
    (stored : values payload=BitVec.ofNat w (packed (some pivot)))
    (corrected : UnrankWordExecution.bits values choices=choiceWord signs outside) :
    let D := code (w:=w) h correction payload choices
    let vals := D.code.eval values
    (vals D.ok).getLsbD 0=(restore pivot signs).isSome ∧
      ∀ x, restore pivot signs=some x → vals D.word=BitVec.ofNat w (PaddedDense.code (x++outside)) := by
  subst h
  let h := pivot.length
  have hx : pivot.length=h := rfl
  let p := packedPivotBits (w:=w) payload h
  let pv := p.code.eval values
  let refs := choices.map (Fin.castLE p.code.le)
  let rd := QRACMConcreteRestoreWord.code (w:=w) (restoreInputs p.refs refs)
  let raw := patchData (w:=w) h payload choices
  let rep := patch (w:=w) h correction payload choices
  let rv := rep.code.eval values
  have pivBits : p.refs.map (fun i => (pv i).getLsbD 0)=pivot := by
    exact packedPivotBits_correct payload values pivot fit htwo stored
  have corrBits : UnrankWordExecution.bits pv refs=choiceWord signs outside :=
    (UnrankWordFinished.bits_prefix p.code values choices).trans corrected
  have bits := restoreInputs_spec pv p.refs refs pivot signs outside (hx.trans hs.symm) pivBits corrBits
  have res := QRACMConcreteRestoreWord.code_correct hw _ _ pv bits
  rw [List.map_fst_zip ((hx.trans hs.symm).le),List.map_snd_zip ((hs.trans hx.symm).le)] at res
  have nonzero : values payload≠0 := by
    rw [stored]
    have b : PaddedDense.code pivot+1<2^w := by
      have l := PaddedDense.code_lt pivot
      have b := Nat.pow_lt_pow_right (by decide : 1<2) fit
      omega
    intro eq
    have eq := congrArg BitVec.toNat eq
    simp [packed,Nat.mod_eq_of_lt b] at eq
  have checked : (rv rep.ok).getLsbD 0=(restore pivot signs).isSome := by
    rw [show (rv rep.ok).getLsbD 0 = ((values correction).getLsbD 0 &&
      !(values payload == 0) && ((raw.code.eval values) raw.ok).getLsbD 0) from
      patch_flag hw h correction payload choices values]
    simp only [flag,Bool.true_and,beq_eq_false_iff_ne.mpr nonzero,Bool.not_false]
    simpa only [raw,patchData,Program.eval_append,rd] using res.1
  constructor
  · simpa only [code,Program.eval_append,Program.eval_prefix,rep,rv] using checked
  · intro x restored
    have bitsOut : rv rep.word=BitVec.ofNat w (PaddedDense.code x) := by
      simpa only [rep,rv,patch,patchData,Program.eval_append,Program.eval_prefix,rd] using res.2 x restored
    have len : x.length=h := by
      exact (IntegerRunResources.restore_length pivot signs x (by
        rw [IntegerRunResources.restore_value]; exact restored)).trans hs
    let orefs := (choices.drop (2*h)).map (Fin.castLE rep.code.le)
    let out := outsideCode (w:=w) orefs
    have rawChoices : UnrankWordExecution.bits rv orefs=outside := by
      rw [show UnrankWordExecution.bits rv orefs=UnrankWordExecution.bits values (choices.drop (2*h)) from
        UnrankWordFinished.bits_prefix rep.code values _]
      unfold UnrankWordExecution.bits
      rw [List.map_drop]
      change (UnrankWordExecution.bits values choices).drop (2*h)=outside
      rw [corrected]
      have tail := choiceWord_drop signs outside
      rw [hs] at tail
      exact tail
    have packedOutside := outside_correct orefs rv outside rawChoices
    simp only [code,Program.eval_append]
    have prior : (out.code.eval rv) (Fin.castLE out.code.le rep.word)=BitVec.ofNat w (PaddedDense.code x) :=
      (out.code.eval_prefix rv rep.word).trans bitsOut
    have joined := join_correct _ _ _ x outside prior packedOutside
    rw [len] at joined
    exact joined

private theorem pivot_refs {w n : ℕ} (pivot : Fin n) (h : ℕ) :
    (pivotBitsCode (w:=w) pivot h).refs.length=h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [pivotBitsCode,List.length_cons,ih]

private theorem restore_length {n : ℕ} (piv corr : List (Fin n)) :
    (restoreInputs piv corr).length≤piv.length := by
  induction piv generalizing corr with
  | nil => simp [restoreInputs]
  | cons p ps ih =>
    cases corr with
    | nil => simp [restoreInputs]
    | cons h xs =>
      cases xs with
      | nil => simp [restoreInputs]
      | cons l cs =>
        simp only [restoreInputs,List.length_cons]
        exact Nat.succ_le_succ (ih cs)

private theorem pivot_records {w n : ℕ} (pivot : Fin n) (h : ℕ) :
    (pivotBitsCode (w:=w) pivot h).code.capturedRecords=0 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    simp only [pivotBitsCode,Program.capturedRecords_append,ih,Nat.add_zero]
    rfl

private theorem packed_records {w n : ℕ} (pivot : Fin n) (h : ℕ) :
    (packedPivotBits (w:=w) pivot h).code.capturedRecords=0 := by
  simp only [packedPivotBits,Program.capturedRecords_append,pivot_records,Nat.add_zero]
  rfl

theorem steps {w n : ℕ} (h : ℕ) (correction pivot : Fin n) (choices : List (Fin n)) :
    (code (w:=w) h correction pivot choices).code.steps≤15*h+4*(choices.length-2*h)+12 := by
  let p := packedPivotBits (w:=w) pivot h
  have patchLen := restore_length p.refs (choices.map (Fin.castLE p.code.le))
  simp only [p,packedPivotBits,pivot_refs] at patchLen
  simp only [code,patch,patchData,Program.steps_append,packedPivotBits_steps,
    QRACMConcreteRestoreWord.steps,QRACMConcreteMaskPack.outside_steps,List.length_map,List.length_drop,
    gate,QRACMConcreteMaskPack.joinCode,Program.steps]
  change _ + (13*(restoreInputs p.refs (choices.map (Fin.castLE p.code.le))).length+2) + _ + _ + _ ≤ _
  have cap : (restoreInputs p.refs (choices.map (Fin.castLE p.code.le))).length≤h := patchLen
  omega

theorem records {w n : ℕ} (h : ℕ) (correction pivot : Fin n) (choices : List (Fin n)) :
    (code (w:=w) h correction pivot choices).code.capturedRecords=0 := by
  simp only [code,patch,patchData,Program.capturedRecords_append,packed_records,QRACMConcreteRestoreWord.records,
    QRACMConcreteMaskPack.outsideCode,SignedKeyWordProgram.build_capturedRecords,
    gate,QRACMConcreteMaskPack.joinCode,Program.capturedRecords,Op.capturedRecords,zero_add]

end PESS.QRACMConcreteReconstruct
