import Analysis.QRACMConcreteAddressKey
import Analysis.QRACMConcreteSecondarySetup
import Analysis.QRACMConcreteExactSetup

/-! Composition from the fixed query address to the selected compressed
pivot payload. Both exact-key and second-prime readers use the same
prefix and preserve the correction choices for mask reconstruction. -/
namespace PESS.QRACMConcretePayload

open QRACMConcreteTable QRACMConcretePivotWord QRACMConcretePivotRows
open QRACMConcreteSecondaryRows QRACMConcreteAddressKey
open CorrectionAccess CorrectionRank CountingEncoding CountingDigits ResidueFamily
open DictionaryWords PESSProof.Dictionary PESSProof.Integer TableWordProgram

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def rows (z : C.Settings) : Fin C.labels → PivotAccess.ExactIndex :=
  letI := C.emptyNe z.1
  pivotRows ws z.1.1.val C.d C.w z.1.2

def masksInRow (z : C.Settings) (i : Fin C.labels) : List PivotAccess.Mask :=
  letI := C.emptyNe z.1
  PivotAccess.enumerate (PivotAccess.pivotBins ws z.1.1.val (z.1.2 i)) (PivotAccess.pivotCap ws.length C.d C.w)

inductive Mode where
  | exact
  | residue

def pivotAt (z : C.Settings) (kind : Mode) (i : Fin C.labels) (k : Fin C.T) (v : ℤ) :
    Option PivotAccess.Mask :=
  let row := rows C z i
  match kind with
  | .exact => row.entries[v]?
  | .residue => ResidueBuckets.lookup row (ResidueBuckets.build z.2.val row.entries.keys)
      z.2.val C.T k.val v

def searchBank (z : C.Settings) : Mode → PivotAccess.ExactIndex
  | .exact => QRACMConcretePivotRows.index ws.sum (rows C z)
  | .residue => QRACMConcretePivotRows.index (z.2.val*C.T-1)
      (fun i => secondary (rows C z i) z.2.val C.T)

theorem bank_cells (z : C.Settings) (kind : Mode) :
    (searchBank C z kind).entries.keys.length≤C.labels*PivotAccess.pivotCap ws.length C.d C.w := by
  let _ := C.emptyNe z.1
  cases kind with
  | exact => exact pivot_cells ws z.1.1.val C.d C.w z.1.2
  | residue =>
    apply packed_cells_bound
    intro i
    exact (pivot_row_size ws _).trans (PivotAccess.enumeration_cap ..)

def keyLimit (z : C.Settings) : Mode → ℕ
  | .exact => ws.sum+1
  | .residue => z.2.val*C.T

private def referenceLookupCode {w n : ℕ} (z : C.Settings) (kind : Mode)
    (source : Source w n) : SignedKeyWordProgram.Code w source.out :=
  match kind with
  | .exact => rowCode ws.sum (rows C z) source.row source.residual
  | .residue => readCode (rows C z) z.2.val C.T source.row source.residual source.secondary

private def lookupCode {w n : ℕ} (z : C.Settings) (kind : Mode)
    (source : Source w n) : SignedKeyWordProgram.Code w source.out :=
  match kind with
  | .exact => QRACMConcreteExactSetup.codeRows ws (masksInRow C z) source.row source.residual
  | .residue => QRACMConcreteSecondarySetup.readFromPrimary
      (fun i => (QRACMConcreteExactSetup.entries ws (masksInRow C z i)).1)
      z.2.val C.T source.row source.residual source.secondary

private theorem lookupCode_eq {w n : ℕ} (z : C.Settings) (kind : Mode) (source : Source w n) :
    lookupCode C z kind source=referenceLookupCode C z kind source := by
  let _ := C.emptyNe z.1
  cases kind with
  | exact =>
    exact QRACMConcreteExactSetup.codeRows_eq ws (masksInRow C z)
      (pivot_range ws z.1.1.val C.d C.w z.1.2) source.row source.residual
  | residue =>
    exact QRACMConcreteSecondarySetup.readFromPrimary_eq _ (rows C z)
      (fun i => QRACMConcreteExactSetup.entries_eq ws (masksInRow C z i))
      z.2.val C.T (C.primeR _ z.2.property).pos source.row source.residual source.secondary

structure Code (w n : ℕ) where
  out : ℕ
  code : Program w n out
  correctionOK : Fin out
  choices : List (Fin out)
  payload : Fin out

def code {w n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) : Code w n :=
  let source := QRACMConcreteAddressKey.execute (w:=w) C z.1 v addr
  let seek := lookupCode C z kind source
  ⟨seek.out,source.code.append seek.code,Fin.castLE seek.code.le source.flag,
    source.choices.map (Fin.castLE seek.code.le),seek.result⟩

private theorem signedValue_bound (ws : List ℕ) (s : List Sign) :
    -(ws.sum:ℤ)≤PESSProof.Dictionary.value ws s ∧
      PESSProof.Dictionary.value ws s≤(ws.sum:ℤ) := by
  induction ws generalizing s with
  | nil => simp [PESSProof.Dictionary.value]
  | cons a ws ih =>
    cases s with
    | nil =>
      have nonnegative : (0:ℤ)≤((a::ws).sum:ℤ) := by positivity
      exact ⟨neg_nonpos.mpr nonnegative,nonnegative⟩
    | cons h ts =>
      obtain ⟨lower,higher⟩ := ih ts
      cases h <;> simp only [PESSProof.Dictionary.value,term,List.sum_cons,Nat.cast_add] <;> omega

private theorem signedFit {w target : ℕ} (s : List Sign) (y : List Bool)
    (fit : target+ws.sum+os.sum<2^(w-1)) :
    SignedWord.Fits w ((target:ℤ)-cost ws os (s,y)) := by
  have fit : (target:ℤ)+(ws.sum:ℤ)+(os.sum:ℤ)<2^(w-1) := by exact_mod_cast fit
  obtain ⟨l,h⟩ := signedValue_bound ws s
  have a : (selectedSum os y:ℤ)≤os.sum := by exact_mod_cast selectedSum_le os y
  have b : 0≤(selectedSum os y:ℤ) := by positivity
  unfold SignedWord.Fits cost
  dsimp only
  constructor <;> omega

private theorem seek_value {w n : ℕ} (z : C.Settings) (kind : Mode) (source : Source w n)
    (vals : Fin source.out → BitVec w) (i : Fin C.labels) (k : Fin C.T) (t : ℤ)
    (hi : vals source.row=BitVec.ofNat w i.val) (hk : vals source.secondary=BitVec.ofNat w k.val)
    (ht : vals source.residual=SignedWord.encode w t) (fit : SignedWord.Fits w t)
    (wide : 1<w) (primeBound : z.2.val<2^w)
    (keyBound : C.labels*keyLimit C z kind≤2^(w-1))
    (stored : (searchBank C z kind).entries.keys.length+1<2^w) :
    let seek := lookupCode C z kind source
    seek.code.eval vals seek.result=BitVec.ofNat w (packed (pivotAt C z kind i k t)) := by
  let _ := C.emptyNe z.1
  change (lookupCode C z kind source).code.eval vals (lookupCode C z kind source).result= _
  rw [lookupCode_eq C z kind source]
  cases kind with
  | exact =>
    exact rowCode_correct ws.sum (rows C z) source.row source.residual vals
      (pivot_range ws z.1.1.val C.d C.w z.1.2) i t fit wide
      (by exact_mod_cast keyBound) stored hi ht
  | residue =>
    have hp := (C.primeR _ z.2.property).pos
    have cap : 0<z.2.val*C.T := Nat.mul_pos hp C.Tpos
    have eq : ((z.2.val*C.T-1:ℕ):ℤ)+1=((z.2.val*C.T:ℕ):ℤ) := by
      exact_mod_cast Nat.sub_add_cancel cap
    exact readCode_correct (rows C z) z.2.val C.T source.row source.residual source.secondary
      vals i t k.val k.isLt fit wide hp primeBound (by rw [eq]; exact_mod_cast keyBound)
      stored hi ht hk

/-- All surviving raw correction words select the same pivot as the
original checked decoder, with an explicit false flag on rejected ranks. -/
theorem code_correct {w n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n)
    (values : Fin n → BitVec w) (a : Address C) (target : ℕ)
    (ha : values addr=BitVec.ofNat w a.val) (hv : values v=BitVec.ofNat w target)
    (wide : 1<w) (hAddr : C.addressSize<2^w) (hTarget : target<2^w)
    (stateWidth : letI := C.modulusNe z.1
      BinWordDecoder.width (bin ws os z.1.1.val C.d (target-(z.1.2 (C.coordinates.symm a).1.1).val:ℤ))≤w)
    (fits : target+ws.sum+os.sum<2^(w-1)) (primeBound : z.2.val<2^w)
    (keyBound : C.labels*keyLimit C z kind≤2^(w-1))
    (stored : (searchBank C z kind).entries.keys.length+1<2^w) :
    letI := C.modulusNe z.1
    let pos := C.coordinates.symm a
    let b := bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 pos.1.1).val)
    let D := code (w:=w) C z kind v addr
    let r := D.code.eval values
    if b.size≤C.corrections ∧ pos.1.2.val<b.size then
      ∃ s : List Sign, ∃ y : List Bool,
        s.length=ws.length ∧ y.length=os.length ∧ support s=C.d ∧
        decodePrepared b pos.1.2.val=some (encoded s y) ∧
        (r D.correctionOK).getLsbD 0=true ∧
        (parseBits (digits ws os z.1.1.val) (UnrankWordExecution.bits r D.choices)).map
          CountingDigits.value=encoded s y ∧
        r D.payload=BitVec.ofNat w (packed (pivotAt C z kind pos.1.1 pos.2 ((target:ℤ)-cost ws os (s,y))))
    else (r D.correctionOK).getLsbD 0=false := by
  let _ := C.modulusNe z.1
  let source := QRACMConcreteAddressKey.execute (w:=w) C z.1 v addr
  let vals := source.code.eval values
  have ops := operands C z.1 v addr values a target ha hv hTarget hAddr stateWidth
  have coords := coordinates_preserved C z.1 v addr values a ha hAddr
  dsimp only at ops coords ⊢
  let pos := C.coordinates.symm a
  let b := bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 pos.1.1).val)
  by_cases live : b.size≤C.corrections ∧ pos.1.2.val<b.size
  · have live' : (bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 (C.coordinates.symm a).1.1).val)).size
        ≤C.corrections ∧ (C.coordinates.symm a).1.2.val<
          (bin ws os z.1.1.val C.d ((target:ℤ)-(z.1.2 (C.coordinates.symm a).1.1).val)).size := live
    rw [ite_eq_left live'] at ops ⊢
    obtain ⟨s,y,hs,hy,hd,parsed,flag,hp,lookup⟩ := ops
    refine ⟨s,y,hs,hy,hd,parsed,?_ ,?_ ,?_⟩
    · simpa only [code,Program.eval_append,Program.eval_prefix] using flag
    · simpa only [code,Program.eval_append,UnrankWordFinished.bits_prefix] using hp
    · simp only [code,Program.eval_append]
      change (lookupCode C z kind source).code.eval vals (lookupCode C z kind source).result=_
      exact seek_value C z kind source vals _ _ _ coords.1 coords.2 lookup
        (signedFit (ws:=ws) (os:=os) s y fits) wide primeBound keyBound stored
  · rw [ite_eq_right (show ¬_ from live)] at ops ⊢
    simpa only [code,Program.eval_append,Program.eval_prefix] using ops


theorem choice_length {w n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    (code (w:=w) C z kind v addr).choices.length=2*ws.length+os.length := by
  simp only [code,List.length_map,execute_choice_length]

private theorem representative_member (ws : List ℕ) (xs : List PivotAccess.Mask) (v : ℤ)
    (x : PivotAccess.Mask) (h : (PaperBirthday.representativeTable (PivotAccess.pivotKey ws) xs)[v]?=some x) :
    x∈xs := by
  induction xs with
  | nil => simp [PaperBirthday.representativeTable] at h
  | cons y ys ih =>
    rw [PaperBirthday.representativeTable,Std.TreeMap.getElem?_insert] at h
    split at h
    · exact Option.some.inj h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem row_length (z : C.Settings) (i : Fin C.labels) (q : ℤ) (x : PivotAccess.Mask)
    (h : (rows C z i).entries[q]?=some x) : x.length=ws.length := by
  let _ := C.emptyNe z.1
  let xs := PivotAccess.enumerate (PivotAccess.pivotBins ws z.1.1.val (z.1.2 i))
    (PivotAccess.pivotCap ws.length C.d C.w)
  have present : x∈xs := representative_member ws xs q x h
  exact ((PivotAccess.enumerate_iff ws z.1.1.val (C.primeP _ z.1.1.property).pos _ _ _).mp present).2.1

theorem pivot_length (z : C.Settings) (kind : Mode) (i : Fin C.labels) (k : Fin C.T) (v : ℤ)
    (x : PivotAccess.Mask) (hit : pivotAt C z kind i k v=some x) : x.length=ws.length := by
  cases kind with
  | exact => exact row_length C z i v x hit
  | residue =>
    dsimp only [pivotAt,ResidueBuckets.lookup] at hit
    split at hit
    · contradiction
    · obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp hit
      exact row_length C z i q x h

def wordBudget (z : C.Settings) (kind : Mode) : ℕ :=
  C.addressSize + C.cap + 2*(ws.sum+os.sum) + z.2.val + z.1.1.val*z.2.val +
  C.labels*keyLimit C z kind + C.labels*PivotAccess.pivotCap ws.length C.d C.w + 1 +
    Population ws os

/-- All indices and signed keys in a query fit one word. The width is
computed from the actual seed metadata and input dimensions. -/
def wordWidth (z : C.Settings) (kind : Mode) : ℕ :=
  (wordBudget C z kind).size + 2*ws.length+os.length+(2*modulus ws z.1.1.val).log2+5

theorem word_width (z : C.Settings) (kind : Mode) (target : ℕ)
    (bound : target≤max C.cap (ws.sum+os.sum)) :
    let w := wordWidth C z kind
    1<w ∧ ws.length<w ∧ C.addressSize<2^w ∧ target<2^w ∧
      (∀ j : ℤ, letI := C.modulusNe z.1
        BinWordDecoder.width (bin ws os z.1.1.val C.d j)≤w) ∧
      target+ws.sum+os.sum<2^(w-1) ∧ z.2.val<2^w ∧
      C.labels*keyLimit C z kind≤2^(w-1) ∧ (searchBank C z kind).entries.keys.length+1<2^w ∧
      Population ws os<2^w ∧ ws.sum+os.sum<2^w ∧ z.1.1.val*z.2.val<2^w := by
  let w := wordWidth C z kind
  let b := wordBudget C z kind
  have large : 1<w := by dsimp [w,wordWidth]; omega
  have enough : b.size≤w-1 := by dsimp [w,b,wordWidth]; omega
  have half : b<2^(w-1) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide : 0<2) enough)
  have full : b<2^w := half.trans (SignedWord.half_lt (by omega))
  have targetBound : target≤C.cap+ws.sum+os.sum := by
    rcases (le_max_iff.mp bound) with h|h <;> omega
  have bank := bank_cells C z kind
  refine ⟨large,by dsimp [w,wordWidth]; omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · intro j
    let _ := C.modulusNe z.1
    unfold BinWordDecoder.width
    change bitLength (digits ws os z.1.1.val)+(2*modulus ws z.1.1.val).log2+3≤_
    rw [(IntegerRunResources.digit_lengths ws os z.1.1.val).1]
    unfold wordWidth
    omega
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) half
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · exact (show C.labels*keyLimit C z kind≤b by unfold b wordBudget; omega).trans half.le
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full
  · exact lt_of_le_of_lt (by unfold b wordBudget; omega) full

theorem steps {w n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    (code (w:=w) C z kind v addr).code.steps≤11*(2*ws.length+os.length)+54+
      26*((searchBank C z kind).entries.keys.length.log2+1) := by
  let source := QRACMConcreteAddressKey.execute (w:=w) C z.1 v addr
  have early : source.code.steps≤11*(2*ws.length+os.length)+27 :=
    QRACMConcreteAddressKey.steps (w:=w) C z.1 v addr
  have search : (lookupCode C z kind source).code.steps≤
      26*((searchBank C z kind).entries.keys.length.log2+1)+27 := by
    rw [lookupCode_eq C z kind source]
    cases kind with
    | exact =>
      simp only [referenceLookupCode,searchBank,rowCode_steps]
      omega
    | residue =>
      simp only [referenceLookupCode,searchBank,readCode,Program.steps_append,rowCode_steps]
      have coordOps : (coordCode (w:=w) z.2.val C.T source.residual source.secondary).code.steps=17 := by
        rfl
      rw [coordOps]
      omega
  simp only [code,Program.steps_append]
  change source.code.steps+(lookupCode C z kind source).code.steps≤_
  omega

theorem records {w n : ℕ} (z : C.Settings) (kind : Mode) (v addr : Fin n) :
    let b := (searchBank C z kind).entries.keys.length
    (code (w:=w) C z kind v addr).code.capturedRecords=
      C.labels+(3*(2*ws.length+os.length)+2)*(2*modulus ws z.1.1.val+1)+b*(b.log2+2)+1 := by
  let source := QRACMConcreteAddressKey.execute (w:=w) C z.1 v addr
  have search : (lookupCode C z kind source).code.capturedRecords=
      (searchBank C z kind).entries.keys.length*((searchBank C z kind).entries.keys.length.log2+2)+1 := by
    rw [lookupCode_eq C z kind source]
    cases kind with
    | exact => exact rowCode_records ws.sum (rows C z) source.row source.residual
    | residue =>
      have coordOps : (coordCode (w:=w) z.2.val C.T source.residual source.secondary).code.capturedRecords=0 := by
        rfl
      simp only [referenceLookupCode,searchBank,readCode,Program.capturedRecords_append,coordOps,rowCode_records,zero_add]
  simp only [code,Program.capturedRecords_append,QRACMConcreteAddressKey.records]
  change _+(lookupCode C z kind source).code.capturedRecords=_
  rw [search]
  omega

/-- The extra physical array setup, once the ordinary exact/secondary
rows are available. The program uses this ordered capture directly. -/
def captureWork (z : C.Settings) (kind : Mode) : ℕ :=
  match kind with
  | .exact => QRACMConcreteOrderedCapture.setupWork ws.sum (rows C z)
  | .residue => QRACMConcreteOrderedCapture.setupWork (z.2.val*C.T-1)
      (fun i => secondary (rows C z i) z.2.val C.T)

theorem capture_work (z : C.Settings) (kind : Mode) :
    captureWork C z kind≤(3*ws.length+10)*(C.labels*PivotAccess.pivotCap ws.length C.d C.w)+2*C.labels+2 := by
  let _ := C.emptyNe z.1
  have cap (i : Fin C.labels) : (rows C z i).entries.keys.length≤PivotAccess.pivotCap ws.length C.d C.w :=
    (pivot_row_size ws _).trans (PivotAccess.enumeration_cap ..)
  cases kind with
  | exact =>
    exact QRACMConcreteOrderedCapture.setup_bound ws.sum (rows C z)
      (pivot_range ws z.1.1.val C.d C.w z.1.2) ws.length (PivotAccess.pivotCap ws.length C.d C.w)
      (fun i k x hit => (row_length C z i k x hit).le) cap
  | residue =>
    apply QRACMConcreteOrderedCapture.setup_bound (z.2.val*C.T-1)
      (fun i => secondary (rows C z i) z.2.val C.T)
      (fun i => secondary_range (rows C z i) z.2.val C.T (C.primeR _ z.2.property).pos)
      ws.length (PivotAccess.pivotCap ws.length C.d C.w)
    · intro i k x hit
      obtain ⟨v,seen⟩ := source_payload (rows C z i) z.2.val C.T k x hit
      exact (row_length C z i v x seen).le
    · intro i
      exact (cells_bound (rows C z i) z.2.val C.T).trans (cap i)

/-- Extra physical dictionary work from the bounded pivot-mask enumeration.
The exact bank uses a counted primary trie and keys sort. The residue bank
also groups through a counted secondary trie before sorting by rank key. -/
def physicalSetupWork (z : C.Settings) (kind : Mode) : ℕ :=
  QRACMConcreteExactSetup.primaryWork ws (masksInRow C z) +
    (match kind with
    | .exact => 0
    | .residue => QRACMConcreteSecondarySetup.groupingFromPrimary
        (fun i => (QRACMConcreteExactSetup.entries ws (masksInRow C z i)).1) z.2.val C.T) +
    captureWork C z kind

def physicalRowFactor : ℕ :=
  8*ws.length+2*ws.sum.size+10*((PivotAccess.pivotCap ws.length C.d C.w).log2+1)+
    2*C.cap.size+2*C.T+39

/-- Count actual preparation of either complete immutable bank. No linear
scan of a large rejected residue bucket is charged or executed. -/
theorem physical_setup_work (z : C.Settings) (kind : Mode) :
    physicalSetupWork C z kind≤physicalRowFactor C*(C.labels*PivotAccess.pivotCap ws.length C.d C.w)+
      C.labels*(ws.length+ws.sum.size+7)+2 := by
  let _ := C.emptyNe z.1
  let b := PivotAccess.pivotCap ws.length C.d C.w
  have bwidth (i : Fin C.labels) (x : PivotAccess.Mask) (hb : x∈masksInRow C z i) : x.length≤ws.length :=
    IntegerRunResources.mask_lengths ws z.1.1.val (C.primeP _ z.1.1.property).pos b (z.1.2 i) x hb
  have count (i : Fin C.labels) : (masksInRow C z i).length≤b :=
    PivotAccess.enumeration_cap (PivotAccess.pivotBins ws z.1.1.val (z.1.2 i)) b
  have sub (i : Fin C.labels) : (rows C z i).entries.keys.length≤b :=
    (pivot_row_size ws _).trans (count i)
  have primary := QRACMConcreteExactSetup.primary_work ws (masksInRow C z) b bwidth count
  have residue := QRACMConcreteSecondarySetup.grouping_work (rows C z) z.2.val C.T b
    (C.primeR _ z.2.property).pos sub
  have primeSize : z.2.val.size≤C.cap.size := Nat.size_le_size
    ((Nat.le_mul_of_pos_left _ (C.primeP _ z.1.1.property).pos).trans (C.upper _ z.1.1.property _ z.2.property))
  have middle : (match kind with
    | .exact => 0
    | .residue => QRACMConcreteSecondarySetup.groupingFromPrimary
        (fun i => (QRACMConcreteExactSetup.entries ws (masksInRow C z i)).1) z.2.val C.T)≤
      C.labels*((2*C.cap.size+2*C.T+8+5*(b.log2+1))*b+1) := by
    cases kind with
    | exact => exact Nat.zero_le _
    | residue =>
      have eq : (fun i => (QRACMConcreteExactSetup.entries ws (masksInRow C z i)).1)=
          fun i => (rows C z i).entries.toList := funext (fun i => QRACMConcreteExactSetup.entries_eq ws _)
      dsimp only
      rw [eq,← QRACMConcreteSecondarySetup.groupingWork]
      apply residue.trans
      gcongr
  have cap : captureWork C z kind≤(3*ws.length+10)*(C.labels*b)+2*C.labels+2 := capture_work C z kind
  unfold physicalSetupWork physicalRowFactor
  have bound := Nat.add_le_add (Nat.add_le_add primary middle) cap
  apply bound.trans_eq
  change _=(8*ws.length+2*ws.sum.size+10*(b.log2+1)+2*C.cap.size+2*C.T+39)*(C.labels*b)+
    C.labels*(ws.length+ws.sum.size+7)+2
  ring

end
end PESS.QRACMConcretePayload
