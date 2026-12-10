import Analysis.QRACMConcretePayload
import Analysis.QRACMConcreteReconstruct

/-! Complete immutable-table decoding through original mask reconstruction.
The last integer or residue validation is independent of these sparse
queries. -/
namespace PESS.QRACMConcreteRawMask

open QRACMConcreteTable QRACMConcretePayload QRACMConcretePivotWord
open CorrectionAccess CorrectionRank CountingEncoding CountingDigits ResidueFamily
open DictionaryWords PESSProof.Dictionary PESSProof.Integer TableWordProgram
open PivotAccess (MaskPair)

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def rawSpec (z : C.Settings) (kind : Mode) (v : ℕ) (addr : Address C) : Option MaskPair :=
  letI := C.modulusNe z.1
  let pos := C.coordinates.symm addr
  let b := bin ws os z.1.1.val C.d ((v:ℤ)-(z.1.2 pos.1.1).val)
  if b.size≤C.corrections ∧ pos.1.2.val<b.size then
    (decodePrepared b pos.1.2.val).bind fun d =>
      let a := PivotAccess.unpack ws.length d
      (pivotAt C z kind pos.1.1 pos.2 ((v:ℤ)-cost ws os a)).bind fun u =>
        (restore u a.1).map (fun x => (x,a.2))
  else none

def code {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    QRACMConcreteReconstruct.Code (wordWidth C z kind) n :=
  let p := QRACMConcretePayload.code (w:=wordWidth C z kind) C z kind v addr
  let restore := QRACMConcreteReconstruct.code ws.length p.correctionOK p.payload p.choices
  ⟨restore.out,p.code.append restore.code,restore.ok,restore.word⟩

/-- The guarded original-mask output agrees on every ordinary address,
including every rejected correction, missing pivot, and incompatible sign. -/
theorem code_correct {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n)
    (a : Address C) (target : ℕ) (bound : target≤max C.cap (ws.sum+os.sum))
    (values : Fin n → BitVec (wordWidth C z kind))
    (ha : values addr=BitVec.ofNat (wordWidth C z kind) a.val)
    (hv : values v=BitVec.ofNat (wordWidth C z kind) target) :
    let D := code C z kind v addr
    let r := D.code.eval values
    (r D.ok).getLsbD 0=(rawSpec C z kind target a).isSome ∧
      ∀ xy, rawSpec C z kind target a=some xy →
        r D.word=BitVec.ofNat (wordWidth C z kind) (PaddedDense.code (xy.1++xy.2)) := by
  let w := wordWidth C z kind
  let _ := C.modulusNe z.1
  let P := QRACMConcretePayload.code (w:=w) C z kind v addr
  let vals := P.code.eval values
  let pos := C.coordinates.symm a
  let s := (target:ℤ)-(z.1.2 pos.1.1).val
  let b := bin ws os z.1.1.val C.d s
  obtain ⟨wide,maskFit,addrFit,targetFit,states,signed,primeFit,keyFit,stored,_,_,_⟩ :=
    word_width C z kind target bound
  have ops := QRACMConcretePayload.code_correct C z kind v addr values a target ha hv
    wide addrFit targetFit (states s) signed primeFit keyFit stored
  have wp : 0<w := by omega
  have two : 2<2^w := (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) wide : (2:ℕ)^1<2^w)
  simp only [code,Program.eval_append]
  unfold rawSpec
  dsimp only at ops ⊢
  by_cases live : b.size≤C.corrections ∧ pos.1.2.val<b.size
  · have eq : (bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 (C.coordinates.symm a).1.1).val)).size
        ≤C.corrections ∧ (C.coordinates.symm a).1.2.val<
          (bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 (C.coordinates.symm a).1.1).val)).size := live
    rw [ite_eq_left eq] at ops ⊢
    obtain ⟨signs,out,hs,hy,hd,decoded,flag,hp,lookup⟩ := ops
    rw [decoded,Option.bind_some,PivotAccess.unpack_encoded ws.length (signs,out) hs]
    let key := (target:ℤ)-cost ws os (signs,out)
    cases pivot : pivotAt C z kind pos.1.1 pos.2 key with
    | none =>
      change pivotAt C z kind (C.coordinates.symm a).1.1 (C.coordinates.symm a).2 key=none at pivot
      rw [pivot] at lookup
      have fail : vals P.payload=0 := by
        simpa [packed] using lookup
      simp only [Option.bind_none]
      exact ⟨QRACMConcreteReconstruct.code_failed wp ws.length P.correctionOK P.payload P.choices vals (Or.inr fail),
        fun _ h => by contradiction⟩
    | some u =>
      change pivotAt C z kind (C.coordinates.symm a).1.1 (C.coordinates.symm a).2 key=some u at pivot
      rw [pivot] at lookup
      have len := pivot_length C z kind pos.1.1 pos.2 key u pivot
      have bits : UnrankWordExecution.bits vals P.choices = QRACMConcreteCorrectionBits.choiceWord signs out := by
        apply QRACMConcreteCorrectionBits.parsed_choice_word ws os z.1.1.val signs out _ hs hy
        · rw [UnrankWordExecution.bits,List.length_map,QRACMConcretePayload.choice_length]
        · exact hp
      have fixed := QRACMConcreteReconstruct.code_correct wp ws.length P.correctionOK P.payload
        P.choices vals u signs out len hs maskFit two flag lookup bits
      have f := fixed.1
      constructor
      · cases h : restore u signs <;> simpa only [Option.bind_some,h,Option.map_some,Option.map_none,Option.isSome_some,Option.isSome_none] using f
      · intro xy hr
        simp only [Option.bind_some] at hr
        obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hr
        exact he ▸ fixed.2 x hx
  · rw [ite_eq_right (show ¬_ from live)] at ops ⊢
    exact ⟨QRACMConcreteReconstruct.code_failed wp ws.length P.correctionOK P.payload P.choices vals (Or.inl ops),
      fun _ h => by contradiction⟩


theorem raw_length (z : C.Settings) (kind : Mode) (v : ℕ) (addr : Address C) (xy : MaskPair)
    (out : rawSpec C z kind v addr=some xy) :
    xy.1.length=ws.length ∧ xy.2.length=os.length := by
  let _ := C.modulusNe z.1
  let pos := C.coordinates.symm addr
  let t := (v:ℤ)-(z.1.2 pos.1.1).val
  let b := bin ws os z.1.1.val C.d t
  dsimp only [rawSpec] at out
  split at out
  · next valid =>
    obtain ⟨⟨s,y⟩,mem,_,code⟩ := total_decode ws os z.1.1.val C.d C.distance t ⟨pos.1.2.val,valid.2⟩
    obtain ⟨ms,my⟩ := Finset.mem_product.mp mem
    obtain ⟨len,_⟩ := (mem_patterns ..).mp (List.mem_toFinset.mp ms)
    have suffix := (mem_masks_iff ..).mp (List.mem_toFinset.mp my)
    rw [code,Option.bind_some,PivotAccess.unpack_encoded ws.length (s,y) len] at out
    obtain ⟨u,_,rest⟩ := Option.bind_eq_some_iff.mp out
    obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp rest
    have hu := IntegerRunResources.restore_length u s x (by rw [IntegerRunResources.restore_value]; exact hit)
    exact eq ▸ ⟨hu.trans len,suffix⟩
  · contradiction

end
end PESS.QRACMConcreteRawMask
