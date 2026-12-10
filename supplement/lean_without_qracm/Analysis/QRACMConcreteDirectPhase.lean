import Analysis.QRACMConcreteReaderWord
import Analysis.QRACMConcreteDirectPrefix
import Analysis.QRACMConcreteSeed
import Analysis.QRACMDrawDirect

/-! Measured direct collision search with the actual retained pivot table. -/
namespace PESS.QRACMConcreteDirectPhase

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteReaderWord ResidueFamily
open QRACMConcreteDirectPrefix QRACMConcreteValidateWord QRACMDraw
open TableWordProgram TableWordQuantum SignedWordProgram
open SearchExecution SearchReindex DenseBin DenseAlgorithmLaw QuantumAmplification

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os) (z : C.Settings)

private def gate {w n : ℕ} (count : ℕ) (point original restored flag : Fin n) : Program w n (n+6) :=
  .step (.arithmetic (.equal original restored)) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=2) 0 (by decide))
    (fresh (n:=n) (k:=2) 1 (by decide)) (old flag 2))) <|
  .step (.arithmetic (.const (BitVec.ofNat w count))) <|
  .step (.arithmetic (.less (old point 4) (fresh (n:=n) (k:=4) 3 (by decide)))) <|
  .step (.arithmetic (.select (fresh (n:=n) (k:=5) 4 (by decide))
    (fresh (n:=n) (k:=5) 2 (by decide)) (fresh (n:=n) (k:=5) 1 (by decide)))) <|
  .done _

private def lastFlag {n : ℕ} : Fin (n+6) := fresh 5 (by decide)

private theorem gate_output {w n : ℕ} (hw : 0<w) (count : ℕ) (point original restored flag : Fin n)
    (values : Fin n → BitVec w) (i : ℕ) (hi : values point=BitVec.ofNat w i)
    (fits : i<2^w) (space : count<2^w) :
    ((gate count point original restored flag).eval values lastFlag).getLsbD 0=
      (decide (i<count) && (!decide (values original=values restored) && (values flag).getLsbD 0)) := by
  simp only [gate,lastFlag,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_old (n:=n) (k:=2),
    snoc_old (n:=n) (k:=3),
    snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),snoc_fresh (n:=n) (k:=2),
    snoc_fresh (n:=n) (k:=3),snoc_fresh (n:=n) (k:=4),snoc_fresh (n:=n) (k:=5),
    old_zero,Nat.reduceLT,↓reduceDIte,hi,BitVec.ult,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt space,booleanWord_lsb hw]
  by_cases h : i<count <;> by_cases eq : values original=values restored <;> simp [h,eq]

private def limit : ℕ := Fintype.card (Domain C)
private def pointReg : Fin 1 := 0

private theorem limit_fits : limit C<2^w C z := by
  let width := w C z
  let b := wordBudget C z .exact
  let n := ws.length+os.length
  have addr : C.addressSize≤b := by unfold b wordBudget; omega
  have widthLe : n+b.size≤width := by unfold width w wordWidth n b; omega
  calc
    limit C = 2^n*C.addressSize := by simp [limit,n,Population]
    _ < 2^n*2^b.size := Nat.mul_lt_mul_of_pos_left (addr.trans_lt (Nat.lt_size_self b)) (by positivity)
    _ = 2^(n+b.size) := (pow_add ..).symm
    _ ≤ 2^width := Nat.pow_le_pow_right (by decide) widthLe

def code : SignedKeyWordProgram.Code (w C z) 1 :=
  let loc := decode (w:=w C z) C.addressSize pointReg
  let k := keyCode (ws++os) (PESS.QRACMConcreteDirectPrefix.inputOut : Fin 4)
  let head := loc.append k.code
  let q := QRACMConcreteReaderWord.code C z .exact k.result (Fin.castLE k.code.le addrOut)
  let pre := head.append q.code
  let tail := gate (limit C) (Fin.castLE pre.le pointReg)
    (Fin.castLE q.code.le (Fin.castLE k.code.le (inputOut : Fin 4))) q.rank q.flag
  ⟨q.out+6,pre.append tail,lastFlag⟩

def source (x : SearchBasis (Domain C)) : Frame (w C z) 1 1 (Fin 4 × Unit) :=
  (fun _ => BitVec.ofNat (w C z) x.1.val, (0,(x.2,())))

private theorem source_inj : Function.Injective (source C z) := by
  intro x y he
  apply Prod.ext
  · have rx := congrArg (fun r : Frame (w C z) 1 1 (Fin 4 × Unit) => r.1 pointReg) he
    have rx : BitVec.ofNat (w C z) x.1.val=BitVec.ofNat (w C z) y.1.val := rx
    apply Fin.ext
    have hx := x.1.isLt.trans_le (padded_fits C z)
    have hy := y.1.isLt.trans_le (padded_fits C z)
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg BitVec.toNat rx
  · exact congrArg (fun r : Frame (w C z) 1 1 (Fin 4 × Unit) => r.2.2.1) he

def selected : Fin (code C z).out × Fin (w C z) :=
  ((code C z).result,⟨0,width_pos C z⟩)

def phase : State (SearchBasis (Domain C)) → State (SearchBasis (Domain C)) :=
  TableWordPhase.logicalTaggedPhase (code C z).code (selected C z) (source C z)

private theorem direct_spec (x : Domain C) :
    directMark (key ws os) (readExact C z) x =
      ((readSpec C z .exact (keyNat ws os x.1) x.2).map fun y => decide (x.1≠y)).getD false := by
  unfold directMark directRecover
  change ((readExact C z (keyNat ws os x.1:ℤ) x.2).bind _).isSome=_
  rw [← exact_spec]
  let a := readSpec C z .exact (keyNat ws os x.1) x.2
  change (a.bind _).isSome=(a.map _).getD false
  cases h : a with
  | none => rfl
  | some y =>
    have hy : keyNat ws os y=keyNat ws os x.1 :=
      readSpec_key C z .exact (keyNat ws os x.1) x.2 y h
    have same : key ws os x.1=key ws os y := by unfold key; rw [hy]
    by_cases e : x.1=y <;> simp [same,e]

/-- The actual direct mark implements the same equal-key, distinct-input
predicate on every computational basis state, including padded ranks. -/
theorem phase_correct (v : State (SearchBasis (Domain C))) :
    phase C z v=phaseFlip (markWith (rank C) (directMark (key ws os) (readExact C z))) v := by
  unfold phase
  rw [TableWordPhase.logicalTaggedPhase_correct _ _ _ (source_inj C z) (fun _ => rfl)]
  congr 1
  funext x
  let width := w C z
  let values := (source C z x).1
  let loc := decode (w:=width) C.addressSize pointReg
  let prev := loc.eval values
  let k := keyCode (w:=width) (ws++os) (inputOut : Fin 4)
  let head := loc.append k.code
  let p := k.code.eval prev
  let q := QRACMConcreteReaderWord.code C z .exact k.result (Fin.castLE k.code.le addrOut)
  let pre := head.append q.code
  let r := q.code.eval p
  let i := Fin.castLE q.code.le (Fin.castLE k.code.le (inputOut : Fin 4))
  let root := Fin.castLE pre.le pointReg
  let finish := gate (w:=width) (limit C) root i q.rank q.flag
  let h := x.1.isLt.trans_le (padded_fits C z)
  have main : r root=BitVec.ofNat width x.1.val := by
    have seen := pre.eval_prefix values pointReg
    simpa only [pre,head,Program.eval_append] using seen.trans (show values pointReg=BitVec.ofNat width x.1.val from rfl)
  have g : (finish.eval r lastFlag).getLsbD 0=
      (decide (x.1.val<limit C) && (!decide (r i=r q.rank) && (r q.flag).getLsbD 0)) :=
    gate_output (width_pos C z) (limit C) root i q.rank q.flag r x.1.val main h (limit_fits C z)
  simp only [TableWordPhase.marker,code,selected,Program.eval_append]
  change ((finish.eval r lastFlag).getLsbD 0 && decide (x.2=0)) = _
  rw [g,markWith]
  change _=(if h : x.1.val<limit C then
    directMark (key ws os) (readExact C z) ((rank C).symm ⟨x.1.val,h⟩) && decide (x.2=0) else false)
  by_cases valid : x.1.val<limit C
  · let slot : Fin (Fintype.card (Domain C)) := ⟨x.1.val,by simpa [limit] using valid⟩
    let input := (rank C).symm slot
    have size := (word_width C z .exact 0 (Nat.zero_le _)).2.2.1
    have ops := decode_correct C.addressSize x.1.val pointReg values rfl h size
    have inputRank : prev inputOut=BitVec.ofNat width input.1.val := by
      rw [(unrank C slot).1]
      exact ops.1
    have inAddr : prev addrOut=BitVec.ofNat width input.2.val := by
      rw [(unrank C slot).2]
      exact ops.2
    have address : p (Fin.castLE k.code.le addrOut)=BitVec.ofNat width input.2.val :=
      (k.code.eval_prefix prev addrOut).trans inAddr
    have oldRank : r i=BitVec.ofNat width input.1.val :=
      (q.code.eval_prefix p _).trans ((k.code.eval_prefix prev _).trans inputRank)
    let bits := PaddedDense.digits (ws.length+os.length) input.1.val
    have bl : bits.length=(ws++os).length := by simp [bits,PaddedDense.digits_length]
    have val := PaddedDense.code_digits (ws.length+os.length) input.1.val input.1.isLt
    have inputFit : input.1.val<2^width := input.1.isLt.trans (word_width C z .exact 0 (Nat.zero_le _)).2.2.2.2.2.2.2.2.2.1
    have kb : 1<width := (word_width C z .exact 0 (Nat.zero_le _)).1
    have hk : p k.result=BitVec.ofNat width (keyNat ws os input.1) := by
      have eq : PESSProof.Integer.selectedSum (ws++os) bits=keyNat ws os input.1 := by
        unfold keyNat
        have hs : (bits.take ws.length).length=ws.length := by
          rw [List.length_take,show bits.length=ws.length+os.length by simpa using bl,Nat.min_eq_left (by omega)]
        have sum := selected_append ws os (bits.take ws.length) (bits.drop ws.length) hs
        simpa [bits,split,inputMask,PivotAccess.natKey,List.take_append_drop] using sum
      rw [← eq]
      have hv : PaddedDense.code bits=input.1.val := val
      exact keyCode_correct kb (ws++os) inputOut prev bits bl (by rwa [hv]) (by rwa [hv])
    have fit : keyNat ws os input.1≤max C.cap (ws.sum+os.sum) := (key_bound ws os input.1).trans (le_max_right ..)
    have result := QRACMConcreteReaderWord.code_correct C z .exact k.result (Fin.castLE k.code.le addrOut)
      input.2 (keyNat ws os input.1) fit p address hk
    let answer := readSpec C z .exact (keyNat ws os input.1) input.2
    have flag : (r q.flag).getLsbD 0=answer.isSome := result.1
    simp only [valid,decide_true,Bool.true_and,↓reduceDIte]
    change ((!decide (r i=r q.rank) && (r q.flag).getLsbD 0) && decide (x.2=0))=
      (directMark (key ws os) (readExact C z) input && decide (x.2=0))
    rw [flag,direct_spec]
    change (!decide (r i=r q.rank) && answer.isSome && decide (x.2=0))=
      ((answer.map (fun y => decide (input.1≠y))).getD false && decide (x.2=0))
    cases out : answer with
    | none => simp only [Option.isSome_none,Option.map_none,Option.getD_none,Bool.and_false]
    | some y =>
      have hr : r q.rank=BitVec.ofNat width y.val := (result.2 y out).1
      have yFit : y.val<2^width := y.isLt.trans (word_width C z .exact 0 (Nat.zero_le _)).2.2.2.2.2.2.2.2.2.1
      have eq : BitVec.ofNat width input.1.val=BitVec.ofNat width y.val ↔ input.1=y := by
        constructor
        · intro e
          apply Fin.ext
          simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt inputFit,Nat.mod_eq_of_lt yFit] using congrArg BitVec.toNat e
        · intro e
          rw [e]
      rw [oldRank,hr]
      by_cases same : input.1=y
      · simp [same]
      · have diff := fun h => same (eq.mp h)
        simpa [same] using (fun (_ : x.2=0) => diff)
  · simp [valid]

/-- The direct collision search uses the same law when its fixed cap is
implemented by a native randomized Grover iteration count. -/
theorem searchLaw_eq (cap : ℕ) [NeZero cap] :
    bindLaw (QRACMNativeRanks.law cap) (fun j => TableWordSearch.searchLaw
      (phase C z) (rank C) (directMark (key ws os) (readExact C z)) (phase_correct C z) j.val) =
      DenseAlgorithmLaw.searchLaw (directMark (key ws os) (readExact C z)) cap := by
  rw [QRACMNativeRanks.uniform]
  exact TableWordSearch.searchLaw_average ..

theorem resources :
    let b := (searchBank C z .exact).entries.keys.length
    (code C z).code.steps≤51*ws.length+29*os.length+82+26*(b.log2+1) ∧
      (code C z).code.capturedRecords=
        C.labels+(3*(2*ws.length+os.length)+2)*(2*CorrectionAccess.modulus ws z.1.1.val+1)+b*(b.log2+2)+1 := by
  let width := w C z
  let k := keyCode (w:=width) (ws++os) (inputOut : Fin 4)
  have high := QRACMConcreteReaderWord.steps C z .exact k.result (Fin.castLE k.code.le addrOut)
  dsimp only [k] at high
  constructor
  · simp only [code,Program.steps_append,QRACMConcreteDirectPrefix.decode,Program.steps,gate,
      keyCode_steps,List.length_append]
    omega
  · simp only [code,Program.capturedRecords_append,QRACMConcreteDirectPrefix.decode,gate,
      Program.capturedRecords,Op.capturedRecords,keyCode_records,QRACMConcreteReaderWord.records,
      Nat.add_zero,Nat.zero_add]

end
end PESS.QRACMConcreteDirectPhase
