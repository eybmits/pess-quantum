import Analysis.QRACMPreparedMarkerLookup
import Analysis.QRACMConcreteReconstruct
import Analysis.QRACMConcreteValidateWord

/-! Press the prepared half's correction, pivot and exact validation into
one word program. Invalid ranks, missing rows and failed restore states
are excluded by the same output guard. -/
namespace PESS.QRACMPrepared

open TableWordProgram SignedWordProgram CorrectionAccess CorrectionRank CountingEncoding CountingDigits
open PivotAccess WindowCappedPivot QRACMConcretePivotRows QRACMConcretePivotWord
open PESSProof.Dictionary PESSProof.Integer DictionaryWords
open UnrankWordExecution

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 5000

attribute [local irreducible] QRACMConcreteReconstruct.code halfPivotCode halfCorrection
  QRACMConcreteValidateWord.keyCode

variable {q : ℕ} [NeZero q]

private def exactGate {w n : ℕ} (key target guard : Fin n) : Program w n (n+3) :=
  .step (.arithmetic (.equal key target)) <|
  .step (.arithmetic (.const 0)) <|
  .step (.arithmetic (.select (old guard 2) (fresh (n:=n) (k:=2) 0 (by decide))
    (fresh (n:=n) (k:=2) 1 (by decide)))) <|
  .done _

private def gateOut {n : ℕ} : Fin (n+3) := fresh 2 (by decide)

private theorem exactGate_correct {w n : ℕ} (hw : 0<w) (key target guard : Fin n)
    (values : Fin n → BitVec w) :
    ((exactGate key target guard).eval values gateOut).getLsbD 0 =
      ((values guard).getLsbD 0 && (values key == values target)) := by
  simp only [exactGate,gateOut,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_old (n:=n) (k:=1),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    snoc_fresh (n:=n) (k:=2),old_zero,Nat.reduceLT,↓reduceDIte]
  cases (values guard).getLsbD 0 <;> simp [booleanWord_lsb hw]

private def halfReconstructCode {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) : QRACMConcreteReconstruct.Code w n :=
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  let x := QRACMConcreteReconstruct.code ws.length (carry c.flag) p.result (c.choices.map carry)
  ⟨x.out,p.code.append x.code,x.ok,x.word⟩

private def halfReconstructCarry {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (i : Fin (halfPivotCode (w:=w) (q:=q) ws d z r lift row rank).out) :
    Fin (halfReconstructCode (w:=w) (q:=q) ws d z r lift row rank).out :=
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  let x := QRACMConcreteReconstruct.code ws.length (carry c.flag) p.result (c.choices.map carry)
  Fin.castLE x.code.le i

/-- The selected word, recomputed ordinary sum and exact lookup guard all
come from the same arithmetic and QRACM instruction list. -/
def halfMarkerCode {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) : QRACMConcreteReconstruct.Code w n :=
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  let target := carry (halfCorrectionTarget (q:=q) ws d z r lift row rank)
  let x := halfReconstructCode (w:=w) (q:=q) ws d z r lift row rank
  let sk := QRACMConcreteValidateWord.keyCode ws x.word
  let check := exactGate (w:=w) sk.result
    (Fin.castLE sk.code.le (halfReconstructCarry (q:=q) ws d z r lift row rank target))
    (Fin.castLE sk.code.le x.ok)
  ⟨sk.out+3,(x.code.append sk.code).append check,gateOut,
    Fin.castLE check.le (Fin.castLE sk.code.le x.word)⟩

omit [NeZero q] in
private theorem halfReconstruct_failed {w n : ℕ} (hw : 0<w) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w)
    (failed : let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
      ((c.code.eval values) c.flag).getLsbD 0 = false ∨ (p.code.eval values) p.result = 0) :
    let x := halfReconstructCode (w:=w) (q:=q) ws d z r lift row rank
    (x.code.eval values x.ok).getLsbD 0 = false := by
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  have hf : (p.code.eval values (carry c.flag)).getLsbD 0 = false ∨ p.code.eval values p.result = 0 := by
    rw [show p.code.eval values (carry c.flag) = c.code.eval values c.flag from
      halfPivotCarry_correct ws d z r lift row rank values c.flag]
    exact failed
  simpa only [halfReconstructCode,Program.eval_append,p,c,carry] using
    QRACMConcreteReconstruct.code_failed hw ws.length (carry c.flag) p.result
      (c.choices.map carry) (p.code.eval values) hf

omit [NeZero q] in
/-- The guarded original sum check cannot revive an earlier failure. -/
theorem halfMarker_failure {w n : ℕ} (hw : 0<w) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w)
    (failed : let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
      ((c.code.eval values) c.flag).getLsbD 0 = false ∨ (p.code.eval values) p.result = 0) :
    let D := halfMarkerCode (w:=w) (q:=q) ws d z r lift row rank
    (D.code.eval values D.ok).getLsbD 0 = false := by
  have h := halfReconstruct_failed hw ws d z r lift row rank values failed
  simp only [halfMarkerCode, Program.eval_append, exactGate_correct hw, Program.eval_prefix, h, Bool.false_and]

omit [NeZero q] in
/-- On a decoded correction and retained pivot, the same computation
implements restoration and the final exact validation in the prepared-half reader. -/
theorem halfMarker_of_decoded {w n : ℕ} (hw : 1<w) (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) (v : ℕ)
    (pivot : List Bool) (signs : List Sign) (hx : pivot.length=ws.length) (hs : signs.length=ws.length)
    (hLen : ws.length < w) (hSum : ws.sum < 2 ^ w) (hv : v < 2 ^ w)
    (hflag : let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      ((c.code.eval values) c.flag).getLsbD 0 = true)
    (hPivot : let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
      (p.code.eval values) p.result = BitVec.ofNat w (packed (some pivot)))
    (hChoice : let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      bits (c.code.eval values) c.choices = QRACMConcreteCorrectionBits.choiceWord signs [])
    (hTarget : let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      c.code.eval values (halfCorrectionTarget (q:=q) ws d z r lift row rank) = BitVec.ofNat w v) :
    let D := halfMarkerCode (w:=w) (q:=q) ws d z r lift row rank
    let vals := D.code.eval values
    let restored := restore pivot signs
    (vals D.ok).getLsbD 0 = (restored.filter (fun x => decide (selectedSum ws x = v))).isSome ∧
      ∀ x, restored = some x → vals D.word = BitVec.ofNat w (PaddedDense.code x) := by
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  let data := p.code.eval values
  let x := halfReconstructCode (w:=w) (q:=q) ws d z r lift row rank
  have flag : (data (carry c.flag)).getLsbD 0 = true := by
    rw [show data (carry c.flag) = c.code.eval values c.flag from
      halfPivotCarry_correct ws d z r lift row rank values c.flag]
    exact hflag
  have hbits : UnrankWordExecution.bits data (c.choices.map carry) =
      QRACMConcreteCorrectionBits.choiceWord signs [] := by
    unfold UnrankWordExecution.bits
    rw [List.map_map]
    have he : (fun i : Fin c.out => !(data (carry i)).getLsbD 0) =
        fun i => !(c.code.eval values i).getLsbD 0 := by
      funext i
      rw [show data (carry i) = c.code.eval values i from
        halfPivotCarry_correct ws d z r lift row rank values i]
    change (c.choices.map (fun i => !(data (carry i)).getLsbD 0)) = _
    rw [he]
    exact hChoice
  have h2 : 2 < 2 ^ w := Nat.pow_lt_pow_right (by decide : 1<2) hw
  have restoredBits := QRACMConcreteReconstruct.code_correct (Nat.zero_lt_of_lt hw) ws.length
    (carry c.flag) p.result (c.choices.map carry) data pivot signs [] hx hs hLen h2 flag hPivot hbits
  have hf : (x.code.eval values x.ok).getLsbD 0 = (restore pivot signs).isSome := by
    simpa only [x,halfReconstructCode,Program.eval_append,p,c,carry,data] using restoredBits.1
  have hxword (u : List Bool) (hu : restore pivot signs = some u) :
      x.code.eval values x.word = BitVec.ofNat w (PaddedDense.code u) := by
    simpa only [x,halfReconstructCode,Program.eval_append,p,c,carry,data,List.append_nil] using restoredBits.2 u hu
  let t := carry (halfCorrectionTarget (q:=q) ws d z r lift row rank)
  have ht : x.code.eval values (halfReconstructCarry (q:=q) ws d z r lift row rank t) =
      BitVec.ofNat w v := by
    simp only [x,halfReconstructCode, halfReconstructCarry,Program.eval_append,Program.eval_prefix,
      t,carry,halfPivotCarry_correct]
    exact hTarget
  have wordLen (u : List Bool) (hu : restore pivot signs = some u) : u.length = ws.length := by
    rw [← hs]
    exact IntegerRunResources.restore_length pivot signs u
      (by rw [IntegerRunResources.restore_value]; exact hu)
  have wordFit (u : List Bool) (hu : restore pivot signs = some u) : PaddedDense.code u < 2 ^ w :=
    (PaddedDense.code_lt u).trans_le (Nat.pow_le_pow_right (by decide) ((wordLen u hu).trans_le hLen.le))
  simp only [halfMarkerCode, Program.eval_append, exactGate_correct (Nat.zero_lt_of_lt hw),
    Program.eval_prefix]
  refine ⟨?_,?_⟩
  · rw [show (x.code.eval values x.ok).getLsbD 0 = (restore pivot signs).isSome from hf]
    cases hr : restore pivot signs with
    | none => simp
    | some u =>
      let S := QRACMConcreteValidateWord.keyCode (w:=w) ws x.word
      have hkey : S.code.eval (x.code.eval values) S.result = BitVec.ofNat w (selectedSum ws u) :=
        QRACMConcreteValidateWord.keyCode_correct hw ws x.word (x.code.eval values) u
          (wordLen u hr) (wordFit u hr) (hxword u hr)
      simp only [Option.isSome_some, Bool.true_and]
      change (S.code.eval (x.code.eval values) S.result ==
        x.code.eval values (halfReconstructCarry (q:=q) ws d z r lift row rank t)) = _
      rw [ht,hkey,RankRecoveryWordProgram.nat_eq _ _ ((selectedSum_le ws u).trans_lt hSum) hv]
      by_cases h : selectedSum ws u=v <;> simp [h]
  · intro u hu
    exact hxword u hu

/-- Convert the checked native result back to its original binary word. -/
def halfMarkerDecode {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) : Option (ModularBranchLaw.Word ws) :=
  let D := halfMarkerCode (w:=w) (q:=q) ws d z r lift row rank
  let after := D.code.eval values
  if (after D.ok).getLsbD 0 then
    some ⟨PaddedDense.digits ws.length (after D.word).toNat, PaddedDense.digits_length _ _⟩
  else none

private theorem halfBin_oob (ws : List ℕ) (p d i : ℕ) [NeZero (modulus ws p)] (s : ℤ)
    (h : (bin ws [] p d s).size ≤ i) : decodePrepared (bin ws [] p d s) i = none := by
  let b := bin ws [] p d s
  let C := CorrectionCircuit.certified ws [] p d s
  change decodePrepared C.table i = none
  rw [C.table_eq, prepared_decode_eq]
  apply (numeric_unrank_none_iff _ _ i).mpr
  rw [← prepared_size_eq, ← C.table_eq]
  exact h

private theorem halfSignedCost_bound (ws : List ℕ) (s : List Sign) :
    -(ws.sum:ℤ) ≤ cost ws [] (s,[]) ∧ cost ws [] (s,[]) ≤ ws.sum := by
  unfold cost
  simp only [selectedSum, Nat.cast_zero, add_zero]
  induction ws generalizing s with
  | nil => simp [PESSProof.Dictionary.value]
  | cons a ws ih =>
    cases s with
    | nil =>
      change -((a::ws).sum:ℤ) ≤ 0 ∧ 0 ≤ ((a::ws).sum:ℤ)
      exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
    | cons t ts =>
      have h := ih ts
      cases t <;> simp only [PESSProof.Dictionary.value, term, List.sum_cons, Nat.cast_add] <;> omega

private theorem halfDecodedFlag {w n : ℕ} (c : UnrankWordFinished.Finished w n)
    (values : Fin n → BitVec w) (probe : List Bool → List ℕ) (xs : Option (List ℕ))
    (h : (UnrankWordFinished.decode c values).map probe = xs) :
    (c.code.eval values c.flag).getLsbD 0 = xs.isSome ∧
      ((c.code.eval values c.flag).getLsbD 0 = true →
        some (probe (bits (c.code.eval values) c.choices)) = xs) := by
  cases he : (c.code.eval values c.flag).getLsbD 0
  · have eq : xs=none := by simpa [UnrankWordFinished.decode,he] using h.symm
    simp [eq]
  · have eq : some (probe (bits (c.code.eval values) c.choices))=xs := by
      simpa [UnrankWordFinished.decode,he] using h
    rw [← eq]
    exact ⟨rfl,fun _ => rfl⟩

private theorem halfRead_eq (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) :
    let _ := halfPrime_ne ws d z
    let s : ℤ := (v.val+q*ix.1.val:ℕ)
    let b := bin ws [] z.1.val d (s-(z.2 ix.2.1).val)
    raw ws d q z v ix =
      (query ws [] (halfRows ws d z ix.2.1) b
        (correctionCap d 0 (SmallSchedule.w ws d)) ix.2.2.val s).bind (asWord ws) := by
  let _ := halfPrime_ne ws d z
  let _ := halfEmptyPrime_ne ws d z
  unfold raw
  simp only [read_slot,halfRows,pivotRows]

/-- Sufficient word ranges for the literal half marker. The signed range
covers both the modular lift and subtraction of any signed correction. -/
structure HalfMarkerRanges (ws : List ℕ) (d q w : ℕ) (z : Settings ws d) : Prop where
  width : 1 < w
  mask : ws.length < w
  target : ws.sum+q < 2^w
  signed : ((2*ws.sum+q:ℕ):ℤ) < (2:ℤ)^(w-1)
  labels : 4000*SmallSchedule.w ws d ≤ 2^w
  ranks : correctionCap d 0 (SmallSchedule.w ws d) ≤ 2^w
  keys : ((4000*SmallSchedule.w ws d:ℕ):ℤ)*((ws.sum:ℤ)+1) ≤ (2:ℤ)^(w-1)
  cells : (QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length+1<2^w
  decoder : let _ := halfPrime_ne ws d z
    ∀ s : ℤ, BinWordDecoder.width (bin ws [] z.1.val d s) ≤ w

/-- Every address of the prepared half is decoded by the literal QRACM
word program, including cap, absent-class, incompatible-sign and wrong-sum
failures. Only the canonical physical encodings enter this comparison. -/
theorem halfMarkerDecode_correct {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) (v : ZMod q) (ix : Address ws d q)
    (hd : d≤ws.length) (bounds : HalfMarkerRanges ws d q w z)
    (hr : values r = BitVec.ofNat w v.val) (hlift : values lift = BitVec.ofNat w ix.1.val)
    (hrow : values row = BitVec.ofNat w ix.2.1.val) (hrank : values rank = BitVec.ofNat w ix.2.2.val) :
    halfMarkerDecode (q:=q) ws d z r lift row rank values = raw ws d q z v ix := by
  let _ := halfPrime_ne ws d z
  let _ := halfEmptyPrime_ne ws d z
  let j := ix.2.1
  let i := ix.2.2.val
  let s := v.val + q*ix.1.val
  let target : ℤ := (s:ℤ)-(z.2 j).val
  let b := bin ws [] z.1.val d target
  let cap := correctionCap d 0 (SmallSchedule.w ws d)
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  have hL : ix.1.val ≤ ws.sum/q := by have := ix.1.isLt; omega
  have hMul : q*ix.1.val ≤ ws.sum :=
    (Nat.mul_le_mul_left q hL).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ws.sum q)
  have hLT : s < ws.sum+q := by dsimp [s]; have := v.val_lt; omega
  have hS : s < 2^w := hLT.trans bounds.target
  have hsum : ws.sum < 2^w := (Nat.le_add_right ws.sum q).trans_lt bounds.target
  have hRow := j.isLt.trans_le bounds.labels
  have hRank := ix.2.2.isLt.trans_le bounds.ranks
  have hf := halfCorrection_eq ws d z r lift row rank values v ix hd bounds.target hRow hRank
    (bounds.decoder target) hr hlift hrow hrank
  change ((UnrankWordFinished.decode c values).map
    (fun bits => (parseBits (digits ws [] z.1.val) bits).map CountingDigits.value)) =
      (if b.size≤cap then decodePrepared b i else none) at hf
  have rawEq := halfRead_eq ws d z v ix
  change raw ws d q z v ix = (query ws [] (halfRows ws d z j) b cap i (s:ℤ)).bind (asWord ws) at rawEq
  rw [rawEq]
  by_cases h : b.size≤cap ∧ i<b.size
  · obtain ⟨correction,hDomain,_,hDecode⟩ :=
      total_decode ws [] z.1.val d hd target ⟨i,h.2⟩
    let signs := correction.1
    have hsy := (Finset.mem_product.mp hDomain).1
    have hSgn : signs.length=ws.length ∧ support signs=d :=
      (mem_patterns ..).mp (List.mem_toFinset.mp hsy)
    have he : correction.2=[] := by
      apply List.length_eq_zero_iff.mp
      exact (mem_masks_iff ..).mp (List.mem_toFinset.mp (Finset.mem_product.mp hDomain).2)
    change decodePrepared b i = some (encoded correction.1 correction.2) at hDecode
    rw [he] at hDecode
    rw [ite_eq_left h.1,hDecode] at hf
    have hD := halfDecodedFlag c values _ _ hf
    have hFlag : (c.code.eval values c.flag).getLsbD 0 = true := hD.1
    have hParse : (parseBits (digits ws [] z.1.val) (bits (c.code.eval values) c.choices)).map
        CountingDigits.value = encoded signs [] := Option.some.inj (hD.2 hFlag)
    have hBits := QRACMConcreteCorrectionBits.parsed_choice_word ws [] z.1.val signs []
      (bits (c.code.eval values) c.choices) hSgn.1 rfl (by
        simp only [UnrankWordExecution.bits, List.length_map, List.length_nil,Nat.add_zero,
          c, halfCorrection_choices_length]) hParse
    have hFit : SignedWord.Fits w ((s:ℤ)-cost ws [] (signs,[])) := by
      have hB := halfSignedCost_bound ws signs
      have hu : (s:ℤ) < (ws.sum:ℤ)+q := by exact_mod_cast hLT
      have hs₀ : (0:ℤ) ≤ s := by positivity
      have hP := bounds.signed
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hP
      unfold SignedWord.Fits
      omega
    have hP := halfPivotCode_correct ws d z r lift row rank values j v.val ix.1.val signs hSgn.1
      hSgn.2 hFit bounds.width bounds.keys bounds.cells hRow hr hlift hrow hParse
    change p.code.eval values p.result =
      BitVec.ofNat w (packed (halfRows ws d z j).entries[(s:ℤ)-cost ws [] (signs,[])]?) at hP
    have ht := halfCorrectionTarget_correct (q:=q) ws d z r lift row rank values j v.val ix.1.val
      hRow hr hlift hrow
    unfold query
    rw [ite_eq_left h,hDecode]
    have hu := unpack_encoded ws.length (signs,[]) hSgn.1
    change unpack ws.length (encoded signs []) = (signs,[]) at hu
    change halfMarkerDecode (q:=q) ws d z r lift row rank values =
      ((((halfRows ws d z j).entries[(s:ℤ)-cost ws [] (unpack ws.length (encoded signs []))]?).bind
        (fun pivot => (restore pivot (unpack ws.length (encoded signs [])).1).bind
          (fun x => some (x,(unpack ws.length (encoded signs [])).2)))).bind (checked ws [] s)).bind
            (asWord ws)
    rw [hu]
    cases hPivot : (halfRows ws d z j).entries[(s:ℤ)-cost ws [] (signs,[])]? with
    | none =>
      have hFail := halfMarker_failure (Nat.zero_lt_of_lt bounds.width) ws d z r lift row rank values
        (Or.inr (by simpa [hPivot, packed] using hP))
      simp [halfMarkerDecode,hFail]
    | some pivot =>
      have hx := halfPivotMask_length ws d z j _ pivot hPivot
      have hpWord : p.code.eval values p.result = BitVec.ofNat w (packed (some pivot)) := by rwa [hPivot] at hP
      have hDone := halfMarker_of_decoded bounds.width ws d z r lift row rank values s pivot signs hx
        hSgn.1 bounds.mask hsum hS hFlag hpWord hBits ht
      rcases hDone with ⟨hYes,hWord⟩
      cases hrestored : restore pivot signs with
      | none =>
        rw [hrestored] at hYes
        simp [halfMarkerDecode,hYes,hrestored]
      | some x =>
        have hLen : x.length=ws.length :=
          (IntegerRunResources.restore_length pivot signs x
            (by rw [IntegerRunResources.restore_value]; exact hrestored)).trans hSgn.1
        have hFin : PaddedDense.code x < 2^w := (PaddedDense.code_lt x).trans_le
          (Nat.pow_le_pow_right (by decide) (hLen.trans_le bounds.mask.le))
        have hDigits : PaddedDense.digits ws.length (PaddedDense.code x) = x := by
          rw [← hLen, PaddedDense.digits_code]
        have hWord' := hWord x hrestored
        have a (k : ℕ) : ((k:ℤ)=(s:ℤ)) ↔ k=s := Int.natCast_inj
        by_cases hSums : selectedSum ws x = s
        · simp [halfMarkerDecode,hYes,hrestored,hSums,hWord',Nat.mod_eq_of_lt hFin,hDigits,
            checked,asWord,hLen,fullValue,selectedSum,a]
        · simp [halfMarkerDecode,hYes,hrestored,hSums,checked,fullValue,selectedSum,a]
  · have hnone : (if b.size≤cap then decodePrepared b i else none) = none := by
      by_cases hc : b.size≤cap
      · rw [ite_eq_left hc]
        apply halfBin_oob
        exact le_of_not_gt (fun hi => h ⟨hc,hi⟩)
      · simp [hc]
    rw [hnone] at hf
    have hD := (halfDecodedFlag c values _ _ hf).1
    have hFail := halfMarker_failure (Nat.zero_lt_of_lt bounds.width) ws d z r lift row rank values
      (Or.inl hD)
    simp [halfMarkerDecode,hFail,query,h]

private def halfDecoderWidth (ws : List ℕ) (d : ℕ) (z : Settings ws d) : ℕ :=
  let _ := halfPrime_ne ws d z
  BinWordDecoder.width (bin ws [] z.1.val d 0)

/-- Public word width of the exact half marker. The sparse record count
affects width only through its binary size. -/
def halfMarkerWidth (ws : List ℕ) (d q : ℕ) (z : Settings ws d) : ℕ :=
  ws.length + 2 + (ws.sum+q).size + (2*ws.sum+q).size +
    (4000*SmallSchedule.w ws d).size + (correctionCap d 0 (SmallSchedule.w ws d)).size +
    ((4000*SmallSchedule.w ws d)*(ws.sum+1)).size +
    ((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length+1).size +
    halfDecoderWidth ws d z

theorem halfMarkerWidth_ranges (ws : List ℕ) (d q : ℕ) (z : Settings ws d) :
    HalfMarkerRanges ws d q (halfMarkerWidth ws d q z) z := by
  let w := halfMarkerWidth ws d q z
  have fits (k : ℕ) (hk : k.size ≤ w) : k < 2 ^ w :=
    (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have fitsSigned (k : ℕ) (hk : k.size+1 ≤ w) : (k:ℤ) < (2:ℤ)^(w-1) := by
    have h := (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) (by omega : k.size ≤ w-1))
    exact_mod_cast h
  have hSigned := fitsSigned (2*ws.sum+q) (by unfold w halfMarkerWidth; omega)
  have hKeys := (fitsSigned ((4000*SmallSchedule.w ws d)*(ws.sum+1)) (by unfold w halfMarkerWidth; omega)).le
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hKeys
  refine ⟨?_,?_,fits _ (by unfold w halfMarkerWidth; omega),hSigned,
    (fits (4000*SmallSchedule.w ws d) (by unfold w halfMarkerWidth; omega)).le,
    (fits (correctionCap d 0 (SmallSchedule.w ws d)) (by unfold w halfMarkerWidth; omega)).le,
    ?_,fits _ (by unfold w halfMarkerWidth; omega),?_⟩
  · unfold halfMarkerWidth
    omega
  · unfold halfMarkerWidth
    omega
  · exact hKeys
  · dsimp only
    intro s
    change halfDecoderWidth ws d z ≤ w
    unfold w halfMarkerWidth
    omega

def halfMarkerInputs (ws : List ℕ) (d : ℕ) (z : Settings ws d) (v : ZMod q) (ix : Address ws d q) :
    Fin 4 → BitVec (halfMarkerWidth ws d q z) :=
  ![BitVec.ofNat _ v.val, BitVec.ofNat _ ix.1.val,
    BitVec.ofNat _ ix.2.1.val, BitVec.ofNat _ ix.2.2.val]

theorem halfMarkerInputs_decode (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) (hd : d≤ws.length) :
    halfMarkerDecode (q:=q) ws d z 0 1 2 3 (halfMarkerInputs ws d z v ix) = raw ws d q z v ix :=
  halfMarkerDecode_correct ws d z 0 1 2 3 _ v ix hd (halfMarkerWidth_ranges ws d q z) rfl rfl rfl rfl

theorem halfMarkerInputs_flag (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) (hd : d≤ws.length) :
    let D := halfMarkerCode (w:=halfMarkerWidth ws d q z) (q:=q) ws d z (0:Fin 4) 1 2 3
    (D.code.eval (halfMarkerInputs ws d z v ix) D.ok).getLsbD 0 = (raw ws d q z v ix).isSome := by
  rw [← halfMarkerInputs_decode ws d z v ix hd]
  dsimp only [halfMarkerDecode]
  split <;> simp_all

/-- Every accepted exact lift already validates the half's modular key. -/
theorem halfMarker_key (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) (x : ModularBranchLaw.Word ws)
    (h : raw ws d q z v ix = some x) : key ws q x = v := by
  let _ := halfPrime_ne ws d z
  let s := v.val+q*ix.1.val
  let b := bin ws [] z.1.val d ((s:ℤ)-(z.2 ix.2.1).val)
  have hr := halfRead_eq ws d z v ix
  change raw ws d q z v ix = (query ws [] (halfRows ws d z ix.2.1) b
    (correctionCap d 0 (SmallSchedule.w ws d)) ix.2.2.val (s:ℤ)).bind (asWord ws) at hr
  rw [hr] at h
  obtain ⟨pair,hPair,hWord⟩ := Option.bind_eq_some_iff.mp h
  have sound := query_sound ws [] _ b _ _ (s:ℤ) hPair
  have vals : pair.1 = x.val := by
    have H := hWord
    unfold asWord at H
    split at H
    · exact congrArg Subtype.val (Option.some.inj H)
    · simp at H
  have he : (selectedSum ws x.val : ℤ) = s := by
    have hy : pair.2=[] := List.length_eq_zero_iff.mp (by simpa using sound.2.1)
    simpa [fullValue,vals,hy,selectedSum] using sound.2.2
  have hN : selectedSum ws x.val = s := by exact_mod_cast he
  change (selectedSum ws x.val : ZMod q) = v
  rw [hN]
  simp [s]

/-- The validated decoder's logical marker is exactly the native marker
for every binary naming function and every fixed table. -/
theorem halfMarker_checked (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (v : ZMod q) (ix : Address ws d q) {b : ℕ} (name : ModularBranchLaw.Word ws → BitVec b) :
    PaperWindowValidated.check (key ws q) name v (raw ws d q z v ix) =
      (raw ws d q z v ix).map name := by
  cases h : raw ws d q z v ix with
  | none => rfl
  | some x => simp [PaperWindowValidated.check,halfMarker_key ws d z v ix x h]

omit [NeZero q] in
/-- The complete checked read counts only linear lengths and the binary
search depth of the captured sparse dictionary. -/
theorem halfMarkerCode_steps {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) :
    (halfMarkerCode (w:=w) (q:=q) ws d z r lift row rank).code.steps ≤
      44*ws.length + 26*((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length.log2+1)+50 := by
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  have hl : c.choices.length = 2*ws.length := halfCorrection_choices_length ws d z r lift row rank
  have hr := QRACMConcreteReconstruct.steps (w:=w) ws.length (carry c.flag) p.result (c.choices.map carry)
  rw [List.length_map,hl,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hr
  have hp := halfPivotCode_steps (w:=w) (q:=q) ws d z r lift row rank
  dsimp only [c,p,carry] at hr
  simp only [halfMarkerCode,halfReconstructCode,Program.steps_append,QRACMConcreteValidateWord.keyCode_steps,
    exactGate,Program.steps]
  omega

end
end PESS.QRACMPrepared
