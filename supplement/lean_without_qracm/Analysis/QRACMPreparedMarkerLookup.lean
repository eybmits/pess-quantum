import Analysis.QRACMPreparedMarkerAddress
import Analysis.QRACMConcreteCorrectionKey
import Analysis.QRACMConcretePivotRows

/-! Read a single exact pivot key from the actual prepared half rows. -/
namespace PESS.QRACMPrepared

open TableWordProgram SignedWordProgram CorrectionAccess CorrectionRank CountingEncoding CountingDigits
open PivotAccess WindowCappedPivot QRACMConcretePivotRows QRACMConcretePivotWord
open PESSProof.Dictionary DictionaryWords

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {q : ℕ} [NeZero q]

def halfRows (ws : List ℕ) (d : ℕ) (z : Settings ws d) :
    Fin (4000*SmallSchedule.w ws d) → ExactIndex :=
  let _ := halfEmptyPrime_ne ws d z
  pivotRows ws z.1.val d (SmallSchedule.w ws d) z.2

/-- The arithmetic/pivot word uses the actual correction choices and the
actual retained row index, without materializing a table over residues. -/
def halfPivotCode {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) : SignedKeyWordProgram.Code w n :=
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code ws [] d (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := rowCode ws.sum (halfRows ws d z)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  ⟨p.out,(c.code.append k.code).append p.code,p.result⟩

omit [NeZero q] in
/-- On a supported correction, the packed result is the same exact
TreeMap entry used by `PivotAccess.read_slot`. The zero payload means absent. -/
theorem halfPivotCode_correct {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w) (i : Fin (4000*SmallSchedule.w ws d))
    (v k : ℕ) (s : List Sign) (hlen : s.length = ws.length) (hSup : support s = d)
    (hSigned : SignedWord.Fits w ((v+q*k:ℕ)-cost ws [] (s,[])))
    (hWide : 1 < w)
    (hKeys : ((4000*SmallSchedule.w ws d:ℕ):ℤ)*((ws.sum:ℤ)+1) ≤ (2:ℤ)^(w-1))
    (hCell : (QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length+1<2^w)
    (hi : i.val < 2^w) (hr : values r = BitVec.ofNat w v) (hlift : values lift = BitVec.ofNat w k)
    (hrow : values row = BitVec.ofNat w i.val)
    (hParse : let _ := halfPrime_ne ws d z
      let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
      (parseBits (digits ws [] z.1.val)
        (UnrankWordExecution.bits (c.code.eval values) c.choices)).map CountingDigits.value = encoded s []) :
    let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
    p.code.eval values p.result = BitVec.ofNat w
      (packed (halfRows ws d z i).entries[((v+q*k:ℕ):ℤ)-cost ws [] (s,[])]?) := by
  let _ := halfPrime_ne ws d z
  let _ := halfEmptyPrime_ne ws d z
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let target := halfCorrectionTarget (w:=w) (q:=q) ws d z r lift row rank
  let ck := QRACMConcreteCorrectionKey.code (w:=w) ws [] d target c.choices
  let valC := c.code.eval values
  have ht := halfCorrectionTarget_correct (q:=q) ws d z r lift row rank values i v k hi hr hlift hrow
  have htarget : valC target = SignedWord.encode w (v+q*k:ℕ) := by
    simpa only [c, valC, target, SignedWord.encode, BitVec.ofInt_natCast] using ht
  have hlenC : c.choices.length = CountingResource.programBits (program 1 ws []) := by
    rw [halfCorrection_choices_length]
    simp [CountingResource.programBits,program,signedDigit,List.map_map,Function.comp_def,Nat.mul_comm]
  have he := QRACMConcreteCorrectionKey.code_correct ws [] z.1.val d target c.choices valC
    (v+q*k:ℕ) s [] hlen rfl hSup htarget hlenC hParse
  have hslot : ck.code.eval valC (Fin.castLE ck.code.le (Fin.castLE c.code.le row)) = BitVec.ofNat w i.val :=
    (ck.code.eval_prefix valC _).trans ((c.code.eval_prefix values row).trans hrow)
  have H := rowCode_correct ws.sum (halfRows ws d z)
    (Fin.castLE ck.code.le (Fin.castLE c.code.le row)) ck.result (ck.code.eval valC)
    (pivot_range ws z.1.val d (SmallSchedule.w ws d) z.2) i
    (((v+q*k:ℕ):ℤ)-cost ws [] (s,[])) hSigned hWide hKeys hCell hslot he
  simpa only [halfPivotCode, Program.eval_append, c, target, ck, valC] using H

def halfPivotCarry {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (i : Fin (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).out) :
    Fin (halfPivotCode (w:=w) (q:=q) ws d z r lift row rank).out :=
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let k := QRACMConcreteCorrectionKey.code (w:=w) ws [] d
    (halfCorrectionTarget (q:=q) ws d z r lift row rank) c.choices
  let p := rowCode (w:=w) ws.sum (halfRows ws d z)
    (Fin.castLE k.code.le (Fin.castLE c.code.le row)) k.result
  Fin.castLE p.code.le (Fin.castLE k.code.le i)

omit [NeZero q] in
theorem halfPivotCarry_correct {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) (values : Fin n → BitVec w)
    (i : Fin (halfCorrection (w:=w) (q:=q) ws d z r lift row rank).out) :
    let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
    let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
    p.code.eval values (halfPivotCarry (q:=q) ws d z r lift row rank i) = c.code.eval values i := by
  simp only [halfPivotCode, halfPivotCarry, Program.eval_append, Program.eval_prefix]

private theorem representative_member (ws : List ℕ) (xs : List Mask) (v : ℤ)
    (x : Mask) (h : (PaperBirthday.representativeTable (pivotKey ws) xs)[v]? = some x) :
    x ∈ xs := by
  induction xs with
  | nil => simp [PaperBirthday.representativeTable] at h
  | cons a xs ih =>
    simp only [PaperBirthday.representativeTable, Std.TreeMap.getElem?_insert] at h
    split at h
    · have h' := (Option.some.inj h).symm
      simp [h']
    · exact List.mem_cons_of_mem _ (ih h)

theorem halfPivotMask_length (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (i : Fin (4000*SmallSchedule.w ws d)) (v : ℤ) (x : Mask)
    (h : (halfRows ws d z i).entries[v]? = some x) : x.length = ws.length := by
  let _ := halfEmptyPrime_ne ws d z
  have h' : (PaperBirthday.representativeTable (pivotKey ws)
      (enumerate (pivotBins ws z.1.val (z.2 i)) (pivotCap ws.length d (SmallSchedule.w ws d))))[v]? =
      some x := h
  have hp := (SmallSchedule.pr ws d z.1.val z.1.property).pos
  exact ((enumerate_iff ws z.1.val hp (z.2 i) _ x).mp (representative_member ws _ v x h')).2.1

omit [NeZero q] in
theorem halfPivotCode_steps {w n : ℕ} (ws : List ℕ) (d : ℕ) (z : Settings ws d)
    (r lift row rank : Fin n) :
    (halfPivotCode (w:=w) (q:=q) ws d z r lift row rank).code.steps ≤
      22*ws.length + 26*((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length.log2+1)+34 := by
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let target := halfCorrectionTarget (w:=w) (q:=q) ws d z r lift row rank
  have h := QRACMConcreteCorrectionKey.steps (w:=w) ws [] d target c.choices
  have hlen : c.choices.length = 2*ws.length := halfCorrection_choices_length ws d z r lift row rank
  dsimp only [c,target] at h hlen
  simp only [halfPivotCode, Program.steps_append, rowCode_steps, halfCorrection_steps]
  omega

end
end PESS.QRACMPrepared
