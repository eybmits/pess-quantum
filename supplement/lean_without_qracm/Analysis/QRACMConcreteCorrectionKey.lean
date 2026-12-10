import Analysis.QRACMConcreteAddressWord
import PESS.SignedKeyWordProgram

/-! Accumulate the ordinary correction cost from the unranker's choice
registers. The signed difference supplied to either captured pivot index
is computed by the same native word sequence. -/
namespace PESS.QRACMConcreteCorrectionKey

open CorrectionAccess CorrectionRank CountingEncoding CountingDigits CountingBitAdditive
open PESSProof.Dictionary DictionaryWords
open TableWordProgram SignedWordProgram

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

private theorem parse_congr {m o : ℕ} (a : List (List (Place m))) (b : List (List (Place o)))
    (shape : a.map List.length=b.map List.length) (word : List Bool) :
    parseBits a word=parseBits b word := by
  induction a generalizing b word with
  | nil => cases b <;> simp_all [parseBits]
  | cons x xs ih =>
    cases b with
    | nil => simp at shape
    | cons y ys =>
      obtain ⟨hl,hh⟩ := List.cons.inj shape
      simp only [parseBits,hl,ih ys hh]

private theorem program_shapes (ws os : List ℕ) (H H' : ℤ) :
    (program H ws os).map List.length=(program H' ws os).map List.length := by
  unfold program
  simp [List.map_map,Function.comp_def,signedDigit,binaryDigit]

private def tailCode {w n : ℕ} (d : ℕ) (target packed : Fin n) : Program w n (n+3) :=
  .step (.arithmetic (.const (SignedWord.encode w (d:ℤ)))) <|
  .step (.arithmetic (.subtract (old target 1) (old packed 1))) <|
  .step (.arithmetic (.add (fresh (n:=n) (k:=2) 1 (by decide))
    (fresh (n:=n) (k:=2) 0 (by decide)))) <|
  .done _

private def tailResult {n : ℕ} : Fin (n+3) := fresh 2 (by decide)

private theorem tail_code_value {w n : ℕ} (d : ℕ) (target packed : Fin n)
    (values : Fin n → BitVec w) (t q : ℤ)
    (ht : values target=SignedWord.encode w t) (hq : values packed=SignedWord.encode w q) :
    (tailCode d target packed).eval values tailResult = SignedWord.encode w (t-q+d) := by
  simp only [tailCode,tailResult,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=2),old_zero,Nat.reduceLT,↓reduceDIte,ht,hq,
    SignedWord.encode_sub,SignedWord.encode_add]

def code {w n : ℕ} (ws os : List ℕ) (d : ℕ) (target : Fin n)
    (choices : List (Fin n)) : SignedKeyWordProgram.Code w n :=
  let work := SignedKeyWordProgram.build (w:=w) (((program 1 ws os).flatten.map Prod.snd).zip choices)
  let tail := tailCode d (Fin.castLE work.code.le target) work.result
  ⟨work.out+3,work.code.append tail,tailResult⟩

/-- For a successfully decoded correction with support d, the emitted
signed key is exactly the lookup target of the existing dictionary. -/
theorem code_correct {w n : ℕ} (ws os : List ℕ) (p d : ℕ) (target : Fin n)
    (choices : List (Fin n)) (values : Fin n → BitVec w) (v : ℤ)
    (s : List Sign) (y : List Bool) (hs : s.length=ws.length) (hy : y.length=os.length)
    (hd : support s=d) (hinput : values target=SignedWord.encode w v)
    (nbits : choices.length=CountingResource.programBits (program 1 ws os))
    (hparse : ((parseBits (digits ws os p) (UnrankWordExecution.bits values choices)).map
      CountingDigits.value)=encoded s y) :
    (code ws os d target choices).code.eval values (code ws os d target choices).result =
      SignedWord.encode w (v-cost ws os (s,y)) := by
  let prog := program 1 ws os
  let work := SignedKeyWordProgram.build (w:=w) ((prog.flatten.map Prod.snd).zip choices)
  let word := UnrankWordExecution.bits values choices
  let vals := work.code.eval values
  have length : word.length=CountingResource.programBits prog := by
    simpa only [word,UnrankWordExecution.bits,List.length_map] using nbits
  have parse : (parseBits (reduced (modulus ws p) prog) word).map CountingDigits.value=encoded s y := by
    have same : parseBits (reduced (modulus ws p) prog) word=parseBits (digits ws os p) word := by
      apply parse_congr
      simp only [prog,digits,reduced,List.map_map,Function.comp_def,List.length_map]
      exact program_shapes ws os _ _
    rw [same]
    exact hparse
  have place := SignedKeyWordProgram.parsed_key (p:=modulus ws p) prog word length
  rw [parse] at place
  have sumKey := SignedKeyWordProgram.build_value ((prog.flatten.map Prod.snd).zip choices) values
  rw [SignedKeyWordProgram.sumValue_placeKey,← place] at sumKey
  change vals work.result=SignedWord.encode w (listKey prog (encoded s y)) at sumKey
  have arith := tail_code_value d (Fin.castLE work.code.le target) work.result vals v
    (listKey prog (encoded s y)) ((work.code.eval_prefix values target).trans hinput) sumKey
  dsimp only [prog] at arith
  rw [packed_key 1 ws os s y hs hy,one_mul,hd] at arith
  rw [show v-(cost ws os (s,y)+(d:ℤ))+(d:ℤ)=v-cost ws os (s,y) by ring] at arith
  simpa only [code,Program.eval_append,work,prog,vals] using arith

theorem steps {w n : ℕ} (ws os : List ℕ) (d : ℕ) (target : Fin n)
    (choices : List (Fin n)) :
    (code (w:=w) ws os d target choices).code.steps≤4*choices.length+4 := by
  simp only [code,Program.steps_append,SignedKeyWordProgram.build_steps,tailCode,Program.steps,
    List.length_zip,List.length_map]
  have h := Nat.min_le_right ((program 1 ws os).flatten.length) choices.length
  omega

theorem records {w n : ℕ} (ws os : List ℕ) (d : ℕ) (target : Fin n) (choices : List (Fin n)) :
    (code (w:=w) ws os d target choices).code.capturedRecords=0 := by
  simp only [code,Program.capturedRecords_append,SignedKeyWordProgram.build_capturedRecords,
    tailCode,Program.capturedRecords,Op.capturedRecords,zero_add]

end PESS.QRACMConcreteCorrectionKey
