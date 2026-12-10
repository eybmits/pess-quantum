import Analysis.QRACMConcreteCorrectionKey

/-! The shared first half of each fixed-table reader. It parses the actual
address, reads its sampled label, unpacks the correction, and prepares
the signed key needed by the next row lookup. -/
namespace PESS.QRACMConcreteAddressKey

open TableWordProgram SignedWordProgram
open QRACMConcreteTable QRACMConcreteAddressWord ResidueFamily
open CorrectionAccess CorrectionRank CountingEncoding CountingDigits CountingBitAdditive
open PESSProof.Dictionary PESSProof.Integer DictionaryWords

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

structure Source (w n : ℕ) where
  out : ℕ
  code : Program w n out
  flag : Fin out
  choices : List (Fin out)
  row : Fin out
  secondary : Fin out
  residual : Fin out

private def sumCode {w n : ℕ} (z : C.First) (v addr : Fin n) :=
  let u := correction (w:=w) C z v addr
  QRACMConcreteCorrectionKey.code (w:=w) ws os C.d (Fin.castLE u.code.le v) u.choices

private theorem address_le {w n : ℕ} (z : C.First) (v addr : Fin n) :
    n+7≤(correction (w:=w) C z v addr).out := by
  let _ := C.modulusNe z
  exact (QRACMConcreteCorrectionReader.reader (w:=w) ws os z.1.val (old v 7)
    labelOut correctionOut C.d C.corrections).code.le

def execute {w n : ℕ} (z : C.First) (v addr : Fin n) : Source w n :=
  let u := correction (w:=w) C z v addr
  let k := sumCode (w:=w) C z v addr
  ⟨k.out,u.code.append k.code,Fin.castLE k.code.le u.flag,
    u.choices.map (Fin.castLE k.code.le),
    Fin.castLE k.code.le (Fin.castLE (address_le (w:=w) C z v addr) rowOut),
    Fin.castLE k.code.le (Fin.castLE (address_le (w:=w) C z v addr) secondaryOut),k.result⟩

theorem choice_length {w n : ℕ} (z : C.First) (v addr : Fin n) :
    (correction (w:=w) C z v addr).choices.length=2*ws.length+os.length := by
  let _ := C.modulusNe z
  let p := z.1.val
  let bin := bin ws os p C.d 0
  let D := CorrectionCircuit.certified ws os p C.d 0
  simp only [correction,QRACMConcreteCorrectionReader.reader,
    QRACMConcreteCorrectionReader.unrank,List.length_map,UnrankWordFinished.build_choices_length]
  change ((boxSteps bin.digits).zip bin.rows).length=_
  exact (BinWordDecoder.cells_length D).trans (IntegerRunResources.digit_lengths ws os p).1

private theorem packed_width (ws os : List ℕ) :
    CountingResource.programBits (program 1 ws os)=2*ws.length+os.length := by
  have h := (IntegerRunResources.digit_lengths ws os 0).1
  unfold digits at h
  rw [CountingRankerCost.reduced_bitLength] at h
  simp [CountingResource.programBits,program,List.map_map,Function.comp_def,signedDigit,binaryDigit] at h ⊢
  omega

private theorem correction_prefix_eval {w n : ℕ} (z : C.First) (v addr : Fin n)
    (values : Fin n → BitVec w) (i : Fin (n+7)) :
    (correction (w:=w) C z v addr).code.eval values
      (Fin.castLE (address_le (w:=w) C z v addr) i) = (QRACMConcreteAddressWord.code C w z addr).eval values i := by
  let _ := C.modulusNe z
  dsimp only [correction]
  rw [Program.eval_append]
  exact Program.eval_prefix ..

/-- Both row coordinates survive the correction and key computations,
including on addresses whose correction is rejected. -/
theorem coordinates_preserved {w n : ℕ} (z : C.First) (v addr : Fin n)
    (values : Fin n → BitVec w) (a : Address C)
    (ha : values addr=BitVec.ofNat w a.val) (addrBound : C.addressSize<2^w) :
    let pos := C.coordinates.symm a
    let D := execute (w:=w) C z v addr
    D.code.eval values D.row=BitVec.ofNat w pos.1.1.val ∧
      D.code.eval values D.secondary=BitVec.ofNat w pos.2.val := by
  have h := QRACMConcreteAddressWord.code_correct C z addr a values ha addrBound
  simp only [execute,Program.eval_append,Program.eval_prefix,correction_prefix_eval]
  exact ⟨h.1,h.2.2.1⟩

/-- On each valid correction rank the actual word sequence computes the
required signed key and keeps the exact choices to restore the mask. -/
theorem operands {w n : ℕ} (z : C.First) (v addr : Fin n)
    (values : Fin n → BitVec w) (a : Address C) (target : ℕ)
    (ha : values addr=BitVec.ofNat w a.val) (hv : values v=BitVec.ofNat w target)
    (hTarget : target<2^w) (hAddr : C.addressSize<2^w)
    (wide : letI := C.modulusNe z
      BinWordDecoder.width (bin ws os z.1.val C.d (target-(z.2 (C.coordinates.symm a).1.1).val:ℤ))≤w) :
    letI := C.modulusNe z
    let pos := C.coordinates.symm a
    let b := bin ws os z.1.val C.d ((target:ℤ)-(z.2 pos.1.1).val)
    let D := execute (w:=w) C z v addr
    let r := D.code.eval values
    if b.size≤C.corrections ∧ pos.1.2.val<b.size then
      ∃ s : List Sign, ∃ y : List Bool,
        s.length=ws.length ∧ y.length=os.length ∧ support s=C.d ∧
        decodePrepared b pos.1.2.val=some (encoded s y) ∧
        (r D.flag).getLsbD 0=true ∧
        (parseBits (digits ws os z.1.val) (UnrankWordExecution.bits r D.choices)).map
          CountingDigits.value=encoded s y ∧
        r D.residual=SignedWord.encode w ((target:ℤ)-cost ws os (s,y))
    else (r D.flag).getLsbD 0=false := by
  let _ := C.modulusNe z
  let pos := C.coordinates.symm a
  let p := z.1.val
  let t := (target:ℤ)-(z.2 pos.1.1).val
  let b := bin ws os p C.d t
  let u := correction (w:=w) C z v addr
  let vals := u.code.eval values
  have lang := correction_eq C z v addr a target values ha hv hTarget hAddr wide
  change (UnrankWordFinished.decode u values).map _ =
    (if b.size≤C.corrections then decodePrepared b pos.1.2.val else none) at lang
  have rawFlag : (u.code.eval values u.flag).getLsbD 0 =
      (UnrankWordFinished.decode u values).isSome := by
    dsimp only [UnrankWordFinished.decode]
    split <;> simp_all
  dsimp only
  by_cases live : b.size≤C.corrections ∧ pos.1.2.val<b.size
  · rw [ite_eq_left live]
    obtain ⟨⟨s,y⟩,mem,_,code⟩ := total_decode ws os p C.d C.distance t ⟨pos.1.2.val,live.2⟩
    obtain ⟨sa,ya⟩ := Finset.mem_product.mp mem
    obtain ⟨hs,hd⟩ := (mem_patterns ..).mp (List.mem_toFinset.mp sa)
    have hy := (mem_masks_iff ..).mp (List.mem_toFinset.mp ya)
    rw [ite_eq_left live.1,code] at lang
    obtain ⟨bits,decode,parse⟩ := Option.map_eq_some_iff.mp lang
    have flag : (u.code.eval values u.flag).getLsbD 0 = true := by rw [rawFlag,decode]; rfl
    have bitsEq : UnrankWordExecution.bits vals u.choices=bits := by
      dsimp only [UnrankWordFinished.decode] at decode
      rw [ite_eq_left flag] at decode
      exact Option.some.inj decode
    have parseEq : (parseBits (digits ws os p) (UnrankWordExecution.bits vals u.choices)).map CountingDigits.value =
        encoded s y := by simpa only [bitsEq] using parse
    have costKey := QRACMConcreteCorrectionKey.code_correct ws os p C.d (Fin.castLE u.code.le v)
      u.choices vals (target:ℤ) s y hs hy hd (by
        rw [show vals (Fin.castLE u.code.le v)=values v from u.code.eval_prefix values v,hv]
        simp [SignedWord.encode]) ((choice_length C z v addr).trans (packed_width ws os).symm) parseEq
    refine ⟨s,y,hs,hy,hd,code,?_ ,?_ ,?_⟩
    · simpa only [execute,Program.eval_append,Program.eval_prefix,u] using flag
    · simpa only [execute,Program.eval_append,UnrankWordFinished.bits_prefix,u,vals] using parseEq
    · simpa only [execute,Program.eval_append,sumCode,u,vals] using costKey
  · rw [ite_eq_right live]
    have absent : UnrankWordFinished.decode u values=none := by
      apply Option.map_eq_none_iff.mp
      rw [lang]
      split
      · next h =>
        have bad : b.size≤pos.1.2.val := by omega
        have eq := CorrectionRank.select_eq (digits ws os p) ((CorrectionAccess.target ws C.d t : ℤ) : ZMod (modulus ws p))
        change b=prepareBin _ _ at eq
        rw [eq,prepared_size_eq] at bad
        rw [eq,prepared_decode_eq]
        exact (numeric_unrank_none_iff ..).mpr bad
      · rfl
    have flag : (u.code.eval values u.flag).getLsbD 0=false := by rw [rawFlag,absent]; rfl
    simpa only [execute,Program.eval_append,Program.eval_prefix,u] using flag


theorem execute_choice_length {w n : ℕ} (z : C.First) (v addr : Fin n) :
    (execute (w:=w) C z v addr).choices.length=2*ws.length+os.length := by
  simp only [execute,List.length_map,choice_length]

theorem steps {w n : ℕ} (z : C.First) (v addr : Fin n) :
    (execute (w:=w) C z v addr).code.steps≤11*(2*ws.length+os.length)+27 := by
  have ar := (correction_ops (w:=w) C z v addr).1
  have k := QRACMConcreteCorrectionKey.steps (w:=w) ws os C.d
    (Fin.castLE (correction (w:=w) C z v addr).code.le v) (correction (w:=w) C z v addr).choices
  rw [choice_length] at k
  simp only [execute,Program.steps_append,ar,sumCode]
  omega

theorem records {w n : ℕ} (z : C.First) (v addr : Fin n) :
    (execute (w:=w) C z v addr).code.capturedRecords=
      C.labels+(3*(2*ws.length+os.length)+2)*(2*modulus ws z.1.val+1) := by
  simp only [execute,Program.capturedRecords_append,(correction_ops (w:=w) C z v addr).2,
    sumCode,QRACMConcreteCorrectionKey.records,Nat.add_zero]

end
end PESS.QRACMConcreteAddressKey
