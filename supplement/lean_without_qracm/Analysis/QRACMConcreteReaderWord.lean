import Analysis.QRACMConcreteRawMask
import Analysis.QRACMConcreteValidateWord

/-! The complete checked fixed-input word reader. It returns an original
mask index, its exact key, and a validation flag. -/
namespace PESS.QRACMConcreteReaderWord

open QRACMConcreteTable QRACMConcretePayload QRACMConcreteRawMask
open QRACMConcreteValidateWord ResidueFamily PivotAccess TableWordProgram
open PESSProof.Integer

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def accepted (z : C.Settings) (kind : Mode) (v k : ℕ) : Prop :=
  match kind with
  | .exact => k=v
  | .residue => k%(z.1.1.val*z.2.val)=v

instance acceptedDecidable (z : C.Settings) (kind : Mode) (v k : ℕ) :
    Decidable (accepted C z kind v k) := by
  cases kind <;> unfold accepted <;> infer_instance

def readSpec (z : C.Settings) (kind : Mode) (v : ℕ) (addr : Address C) : Option (Input ws os) :=
  (rawSpec C z kind v addr).bind fun xy =>
    if accepted C z kind v (natKey ws os xy) then encode ws os xy else none

theorem readSpec_key (z : C.Settings) (kind : Mode) (v : ℕ) (a : Address C)
    (x : Input ws os) (hit : readSpec C z kind v a=some x) :
    accepted C z kind v (keyNat ws os x) := by
  obtain ⟨xy,seen,guarded⟩ := Option.bind_eq_some_iff.mp hit
  by_cases ok : accepted C z kind v (natKey ws os xy)
  · rw [ite_eq_left ok] at guarded
    obtain ⟨h₁,_⟩ := raw_length C z kind v a xy seen
    have merged := encode_sound ws os xy x guarded
    have equal : xy=split ws os x := by
      apply Prod.ext
      · simpa only [merge,split,List.take_left' h₁] using congrArg (List.take ws.length) merged
      · simpa only [merge,split,List.drop_left' h₁] using congrArg (List.drop ws.length) merged
    simpa only [equal,keyNat] using ok
  · simp [ok] at guarded

private def gate {w n : ℕ} (z : C.Settings) (kind : Mode) (key target ok : Fin n) :
    SignedKeyWordProgram.Code w n :=
  match kind with
  | .exact => exactCode key target ok
  | .residue => residueCode (z.1.1.val*z.2.val) key target ok

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  flag : Fin out
  rank : Fin out
  key : Fin out

def code {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    Code (wordWidth C z kind) n :=
  let raw := QRACMConcreteRawMask.code C z kind v addr
  let sum := keyCode (ws++os) raw.word
  let head := raw.code.append sum.code
  let chk := gate C z kind sum.result (Fin.castLE head.le v) (Fin.castLE sum.code.le raw.ok)
  ⟨chk.out,head.append chk.code,chk.result,Fin.castLE chk.code.le (Fin.castLE sum.code.le raw.word),
    Fin.castLE chk.code.le sum.result⟩

private theorem gate_output {w n : ℕ} (hw : 0<w) (z : C.Settings) (kind : Mode)
    (key target ok : Fin n) (values : Fin n → BitVec w) (g : Bool) (k v : ℕ)
    (flag : (values ok).getLsbD 0=g) (hk : values key=BitVec.ofNat w k)
    (hv : values target=BitVec.ofNat w v) (keyFit : k<2^w) (targetFit : v<2^w)
    (modulusFit : z.1.1.val*z.2.val<2^w) :
    let D := gate C z kind key target ok
    (D.code.eval values D.result).getLsbD 0=(g && decide (accepted C z kind v k)) := by
  cases kind with
  | exact => exact exact_correct hw key target ok values g k v flag hk hv keyFit targetFit
  | residue =>
    exact residue_correct hw (z.1.1.val*z.2.val) key target ok values g k v flag hk hv keyFit targetFit modulusFit

private theorem gate_reject {w n : ℕ} (z : C.Settings) (kind : Mode)
    (key target ok : Fin n) (values : Fin n → BitVec w)
    (flag : (values ok).getLsbD 0=false) :
    let D := gate C z kind key target ok
    (D.code.eval values D.result).getLsbD 0=false := by
  cases kind with
  | exact => exact exact_reject _ _ _ values flag
  | residue => exact residue_reject _ _ _ _ values flag

/-- All checked decoder outputs are correct, including the zero phase flag
on a failed correction, failed pivot, failed restoration, or invalid key. -/
theorem code_correct {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) (a : Address C)
    (target : ℕ) (bound : target≤max C.cap (ws.sum+os.sum))
    (values : Fin n → BitVec (wordWidth C z kind))
    (ha : values addr=BitVec.ofNat (wordWidth C z kind) a.val)
    (hv : values v=BitVec.ofNat (wordWidth C z kind) target) :
    let w := wordWidth C z kind
    let D := code C z kind v addr
    let r := D.code.eval values
    let spec := readSpec C z kind target a
    (r D.flag).getLsbD 0=spec.isSome ∧
      ∀ x, spec=some x →
        r D.rank=BitVec.ofNat w x.val ∧ r D.key=BitVec.ofNat w (keyNat ws os x) := by
  let w := wordWidth C z kind
  let raw := QRACMConcreteRawMask.code C z kind v addr
  let rv := raw.code.eval values
  let sum := keyCode (w:=w) (ws++os) raw.word
  let sumProgram := raw.code.append sum.code
  let sv := sum.code.eval rv
  obtain ⟨wide,_,_,targetFit,_,_,_,_,_,domainFit,sumFit,modulusFit⟩ := word_width C z kind target bound
  have hw : 0<w := by omega
  have input := QRACMConcreteRawMask.code_correct C z kind v addr a target bound values ha hv
  have valIn : sv (Fin.castLE sumProgram.le v)=BitVec.ofNat w target := by
    have old := sumProgram.eval_prefix values v
    simpa only [sumProgram,Program.eval_append,rv,sv,hv] using old
  have earlyFlag : (sv (Fin.castLE sum.code.le raw.ok)).getLsbD 0=(rawSpec C z kind target a).isSome := by
    rw [show sv (Fin.castLE sum.code.le raw.ok)=rv raw.ok from sum.code.eval_prefix rv raw.ok]
    exact input.1
  let finish := gate (w:=w) C z kind sum.result (Fin.castLE sumProgram.le v) (Fin.castLE sum.code.le raw.ok)
  let done := finish.code.eval sv
  simp only [code,Program.eval_append]
  change (done finish.result).getLsbD 0=(readSpec C z kind target a).isSome ∧
    ∀ x, readSpec C z kind target a=some x →
      done (Fin.castLE finish.code.le (Fin.castLE sum.code.le raw.word))=BitVec.ofNat w x.val ∧
      done (Fin.castLE finish.code.le sum.result)=BitVec.ofNat w (keyNat ws os x)
  unfold readSpec
  cases hr : rawSpec C z kind target a with
  | none =>
    have invalid : (sv (Fin.castLE sum.code.le raw.ok)).getLsbD 0=false := earlyFlag.trans (by simp [hr])
    simp only [Option.bind_none]
    refine ⟨?_,fun _ h => by contradiction⟩
    exact gate_reject C z kind sum.result (Fin.castLE sumProgram.le v)
      (Fin.castLE sum.code.le raw.ok) sv invalid
  | some xy =>
    obtain ⟨h₁,h₂⟩ := raw_length C z kind target a xy hr
    let x := xy.1++xy.2
    have hlen : x.length=(ws++os).length := by simp [x,h₁,h₂]
    have hcode : PaddedDense.code x<2^w := by
      have h := PaddedDense.code_lt x
      rw [hlen,List.length_append] at h
      exact h.trans domainFit
    have out : rv raw.word=BitVec.ofNat w (PaddedDense.code x) := input.2 xy hr
    have hvkey := keyCode_correct wide (ws++os) raw.word rv x hlen hcode out
    have sumAgree : selectedSum (ws++os) x = natKey ws os xy :=
      selected_append ws os xy.1 xy.2 h₁
    have sumEq : sv sum.result=BitVec.ofNat w (natKey ws os xy) := by
      rw [← sumAgree]
      exact hvkey
    have sumBound : natKey ws os xy<2^w :=
      (Nat.add_le_add (selectedSum_le ..) (selectedSum_le ..)).trans_lt sumFit
    have check := gate_output C hw z kind sum.result (Fin.castLE sumProgram.le v) (Fin.castLE sum.code.le raw.ok)
      sv true (natKey ws os xy) target (earlyFlag.trans (by simp [hr])) sumEq valIn sumBound targetFit modulusFit
    change (done finish.result).getLsbD 0=(true && decide (accepted C z kind target (natKey ws os xy))) at check
    simp only [Option.bind_some]
    by_cases ok : accepted C z kind target (natKey ws os xy)
    · obtain ⟨u,enc⟩ := encode_exists ws os xy h₁ h₂
      rw [ite_eq_left ok,enc]
      refine ⟨by simpa only [ok,decide_true,Bool.true_and,Option.isSome_some] using check,?_⟩
      intro r re
      obtain rfl := Option.some.inj re
      have merged := encode_sound ws os xy u enc
      have val : PaddedDense.code x=u.val := by
        change PaddedDense.code (merge xy)=u.val
        rw [merged]
        exact PaddedDense.code_digits _ _ u.isLt
      have outKey : natKey ws os xy=keyNat ws os u := by
        have equal : xy=split ws os u := by
          apply Prod.ext
          · simpa only [merge,split,List.take_left' h₁] using congrArg (List.take ws.length) merged
          · simpa only [merge,split,List.drop_left' h₁] using congrArg (List.drop ws.length) merged
        simp only [equal,keyNat]
      constructor
      · simp only [done,Program.eval_prefix,sv]
        exact out.trans (congrArg (BitVec.ofNat w) val)
      · simp only [done,Program.eval_prefix]
        exact sumEq.trans (congrArg (BitVec.ofNat w) outKey)
    · rw [ite_eq_right ok]
      exact ⟨by simpa only [ok,decide_false,Bool.true_and,Option.isSome_none] using check,
        fun _ h => by contradiction⟩


private theorem exact_unchecked (z : C.Settings) (target : ℕ) (a : Address C) :
    let _ := C.modulusNe z.1
    let pos := C.coordinates.symm a
    let b := CorrectionAccess.bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 pos.1.1).val)
    PivotAccess.query ws os (rows C z pos.1.1) b C.corrections pos.1.2.val target =
      (rawSpec C z .exact target a).bind (PivotAccess.checked ws os target) := by
  let _ := C.modulusNe z.1
  dsimp only [PivotAccess.query,rawSpec,pivotAt]
  split
  · simp only [Option.map_eq_bind]
    rfl
  · rfl

/-- The guarded specification is the actual exact reader used by the direct
search on the original integer keys. -/
theorem exact_spec (z : C.Settings) (target : ℕ) (a : Address C) :
    readSpec C z .exact target a=readExact C z (target:ℤ) a := by
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  unfold readExact
  rw [Equiv.symm_apply_apply]
  have read := PivotAccess.read_slot ws os z.1.1.val C.d C.w z.1.2 i C.corrections j.val target
  change readSpec C z .exact target (C.coordinates ((i,j),k)) =
    (PivotAccess.read (PivotAccess.build ws os z.1.1.val C.d C.w z.1.2) ws os
      C.corrections target i.val j.val).bind (encode ws os)
  rw [read]
  have raw := exact_unchecked C z target (C.coordinates ((i,j),k))
  simp only [Equiv.symm_apply_apply] at raw
  change readSpec C z .exact target (C.coordinates ((i,j),k)) =
    (PivotAccess.query ws os (rows C z i) _ C.corrections j.val target).bind (encode ws os)
  rw [raw,Option.bind_assoc,readSpec]
  apply Option.bind_congr
  intro xy seen
  have len := raw_length C z .exact target (C.coordinates ((i,j),k)) xy seen
  unfold PivotAccess.checked accepted
  have same : PivotAccess.fullKey ws os xy=(target:ℤ) ↔ natKey ws os xy=target := by
    rw [PivotAccess.intKey]
    exact_mod_cast (Iff.rfl : natKey ws os xy=target ↔ natKey ws os xy=target)
  change (if natKey ws os xy=target then encode ws os xy else none) =
    (if xy.1.length=ws.length ∧ xy.2.length=os.length ∧
        DictionaryWords.fullValue ws os xy.1 xy.2=(target:ℤ) then some xy else none).bind (encode ws os)
  have exactEq : DictionaryWords.fullValue ws os xy.1 xy.2=(target:ℤ) ↔ natKey ws os xy=target := same
  by_cases valid : natKey ws os xy=target <;> simp [len.1,len.2,exactEq,valid]


private theorem residue_unchecked (z : C.Settings) (target : Fin C.cap) (a : Address C) :
    C.decode z target a=(rawSpec C z .residue target.val a).bind
      (ResidueQuery.validate ws os (z.1.1.val*z.2.val) target.val) := by
  let _ := C.modulusNe z.1
  let _ := C.emptyNe z.1
  obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := C.coordinates.surjective a
  obtain ⟨p,r⟩ := z
  rw [C.decode_slot]
  simp only [ResidueQuery.read,rawSpec,Equiv.symm_apply_apply,pivotAt,rows]
  split
  · simp only [Option.map_eq_bind]
    rfl
  · rfl

/-- The guarded specification is the actual padded residue reader used by
short search and the sampled partner continuation. -/
theorem residue_spec (capEq : C.cap=4*BlockSize ws)
    (z : C.Settings) (target : Fin (4*BlockSize ws)) (a : Address C) :
    readSpec C z .residue target.val a=readResidue C capEq (z,target) a := by
  unfold readResidue
  have raw := residue_unchecked C z (Fin.cast capEq.symm target) a
  change C.decode z (Fin.cast capEq.symm target) a =
    (rawSpec C z .residue target.val a).bind
      (ResidueQuery.validate ws os (z.1.1.val*z.2.val) target.val) at raw
  rw [raw]
  change _=((rawSpec C z .residue target.val a).bind
    (ResidueQuery.validate ws os (z.1.1.val*z.2.val) target.val)).bind
      (fun a => if label C capEq z (natKey ws os a)=target then encode ws os a else none)
  rw [Option.bind_assoc,readSpec]
  apply Option.bind_congr
  intro xy seen
  have len := raw_length C z .residue target.val a xy seen
  let Q := z.1.1.val*z.2.val
  have labelEq : label C capEq z (natKey ws os xy)=target ↔
      natKey ws os xy%Q=target.val := by
    rw [Fin.ext_iff]
    change ((natKey ws os xy:ℤ)%(Q:ℤ)).toNat=target.val ↔ _
    rw [← Int.natCast_emod]
    rfl
  change (if natKey ws os xy%Q=target.val then encode ws os xy else none) =
    (ResidueQuery.validate ws os Q target.val xy).bind
      (fun a => if label C capEq z (natKey ws os a)=target then encode ws os a else none)
  by_cases canonical : natKey ws os xy%Q=target.val
  · have points : fullKey ws os xy%(Q:ℤ)=(target.val:ℤ)%(Q:ℤ) := by
      rw [intKey,← Int.natCast_emod,canonical]
      have r : target.val%Q=target.val := by rw [← canonical,Nat.mod_mod]
      rw [← Int.natCast_emod,r]
    simp [canonical,labelEq,ResidueQuery.validate,len.1,len.2,points]
  · have different : label C capEq z (natKey ws os xy)≠target := fun h => canonical (labelEq.mp h)
    unfold ResidueQuery.validate
    rw [ite_eq_right canonical]
    split <;> simp [different]

private theorem gate_steps {w n : ℕ} (z : C.Settings) (kind : Mode) (v key ok : Fin n) :
    (gate (w:=w) C z kind v key ok).code.steps≤5 := by
  cases kind
  · exact (by decide : 3≤5)
  · exact Nat.le_refl 5

private theorem gate_records {w n : ℕ} (z : C.Settings) (kind : Mode) (v key ok : Fin n) :
    (gate (w:=w) C z kind v key ok).code.capturedRecords=0 := by
  cases kind <;> rfl

/-- The arithmetic and lookup sequence is linear in the input length and
logarithmic in the number of captured pivot keys. -/
theorem steps {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    (code C z kind v addr).code.steps≤44*ws.length+22*os.length+72+
      26*((searchBank C z kind).entries.keys.length.log2+1) := by
  let w := wordWidth C z kind
  let p := QRACMConcretePayload.code (w:=w) C z kind v addr
  let r := QRACMConcreteReconstruct.code (w:=w) ws.length p.correctionOK p.payload p.choices
  let d := QRACMConcreteRawMask.code C z kind v addr
  let k := keyCode (w:=w) (ws++os) d.word
  let a := d.code.append k.code
  let g := gate (w:=w) C z kind k.result (Fin.castLE a.le v) (Fin.castLE k.code.le d.ok)
  have sp : p.code.steps≤11*(2*ws.length+os.length)+54+
      26*((searchBank C z kind).entries.keys.length.log2+1) := QRACMConcretePayload.steps (w:=w) C z kind v addr
  have sr : r.code.steps≤15*ws.length+4*(p.choices.length-2*ws.length)+12 :=
    QRACMConcreteReconstruct.steps (w:=w) ws.length p.correctionOK p.payload p.choices
  have hl : p.choices.length=2*ws.length+os.length := QRACMConcretePayload.choice_length (w:=w) C z kind v addr
  have sk := keyCode_steps (w:=w) (ws++os) d.word
  rw [List.length_append] at sk
  change k.code.steps=7*(ws.length+os.length)+1 at sk
  have sg : g.code.steps≤5 := gate_steps (w:=w) C z kind k.result (Fin.castLE a.le v) (Fin.castLE k.code.le d.ok)
  simp only [code,QRACMConcreteRawMask.code,Program.steps_append]
  change p.code.steps+r.code.steps+k.code.steps+g.code.steps≤_
  rw [hl] at sr
  omega

/-- Number of captured records in the literal reader, including repeated
references to immutable key words in the binary search. -/
theorem records {n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    let b := (searchBank C z kind).entries.keys.length
    (code C z kind v addr).code.capturedRecords=
      C.labels+(3*(2*ws.length+os.length)+2)*(2*CorrectionAccess.modulus ws z.1.1.val+1)+b*(b.log2+2)+1 := by
  simp only [code,QRACMConcreteRawMask.code,Program.capturedRecords_append,gate_records,
    QRACMConcreteReconstruct.records,keyCode_records,QRACMConcretePayload.records,Nat.add_zero]

end
end PESS.QRACMConcreteReaderWord
