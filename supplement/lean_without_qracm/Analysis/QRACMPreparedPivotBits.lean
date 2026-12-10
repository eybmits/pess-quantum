import Analysis.QRACMConcretePivotWord

/-! Read the packed pivot payload as individual little-endian wire values. -/
namespace PESS.QRACMPrepared

open TableWordProgram SignedWordProgram

noncomputable section

set_option maxHeartbeats 1500000

structure PivotBits (w n : ℕ) where
  out : ℕ
  code : Program w n out
  refs : List (Fin out)

private def shiftPivotWord {w n : ℕ} (word : Fin n) : Program w n (n+2) :=
  .step (.arithmetic (.const (BitVec.ofNat w 2))) <|
  .step (.arithmetic (.divide (old word 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .done _

private def shifted {n : ℕ} : Fin (n+2) := fresh 1 (by decide)

private theorem shiftPivotWord_correct {w n : ℕ} (word : Fin n) (values : Fin n → BitVec w)
    (v : ℕ) (hv : v < 2^w) (h2 : 2 < 2^w) (hin : values word = BitVec.ofNat w v) :
    (shiftPivotWord word).eval values shifted = BitVec.ofNat w (v/2) := by
  simp only [shiftPivotWord,shifted,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
    snoc_old (n:=n) (k:=0),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
    old_zero,Nat.reduceLT,↓reduceDIte,hin,SignedWord.ofNat_div hv h2]

/-- Keep each successive low bit by retaining the divided work word. -/
def pivotBitsCode {w n : ℕ} (word : Fin n) : ℕ → PivotBits w n
  | 0 => ⟨n,.done n,[]⟩
  | h+1 =>
    let shift := shiftPivotWord (w:=w) word
    let tail := pivotBitsCode (w:=w) (shifted (n:=n)) h
    let code := shift.append tail.code
    ⟨tail.out,code,Fin.castLE code.le word :: tail.refs⟩

theorem pivotBitsCode_correct {w n : ℕ} (word : Fin n) (count : ℕ) (values : Fin n → BitVec w)
    (v : ℕ) (hv : v < 2^w) (h2 : 2 < 2^w) (hin : values word = BitVec.ofNat w v) :
    let P := pivotBitsCode word count
    P.refs.map (fun i => (P.code.eval values i).getLsbD 0) = PaddedDense.digits count v := by
  induction count generalizing n v with
  | zero => rfl
  | succ h ih =>
    have ht := shiftPivotWord_correct word values v hv h2 hin
    simp only [pivotBitsCode, List.map_cons, PaddedDense.digits]
    rw [Program.eval_prefix, hin, BitVec.getLsbD_ofNat, Nat.testBit_zero]
    have wp : 0 < w := by
      by_contra! h
      obtain rfl : w = 0 := by omega
      simp at h2
    simp only [wp, decide_true, Bool.true_and, Program.eval_append, List.cons.injEq, true_and]
    exact ih shifted ((shiftPivotWord word).eval values) (v/2)
      ((Nat.div_le_self v 2).trans_lt hv) ht

theorem pivotBitsCode_steps {w n : ℕ} (word : Fin n) (count : ℕ) :
    (pivotBitsCode (w:=w) word count).code.steps=2*count := by
  induction count generalizing n with
  | zero => rfl
  | succ h ih => simp [pivotBitsCode, shiftPivotWord, Program.steps_append, Program.steps, ih]; omega

private def unpackPivot {w n : ℕ} (packed : Fin n) : Program w n (n+2) :=
  .step (.arithmetic (.const (BitVec.ofNat w 1))) <|
  .step (.arithmetic (.subtract (old packed 1) (fresh (n:=n) (k:=1) 0 (by decide)))) <|
  .done _

/-- A nonzero pivot payload has a one-based packed mask. Guard zero before
using the extracted bits of an unsuccessful pivot lookup. -/
def packedPivotBits {w n : ℕ} (payload : Fin n) (count : ℕ) : PivotBits w n :=
  let out := pivotBitsCode (w:=w) (shifted (n:=n)) count
  ⟨out.out,(unpackPivot payload).append out.code,out.refs⟩

/-- On a found pivot, the list of low-bit references represents its exact
original mask. The proof uses the same packing as `rowCode_correct`. -/
theorem packedPivotBits_correct {w n : ℕ} (payload : Fin n) (values : Fin n → BitVec w)
    (x : List Bool) (fit : x.length < w) (h2 : 2 < 2^w)
    (hin : values payload = BitVec.ofNat w (QRACMConcretePivotWord.packed (some x))) :
    let P := packedPivotBits payload x.length
    P.refs.map (fun i => (P.code.eval values i).getLsbD 0) = x := by
  have hw : 1 < 2^w := by omega
  have hx : PaddedDense.code x < 2 ^ w := (PaddedDense.code_lt x).trans_le
    (Nat.pow_le_pow_right (by decide) fit.le)
  have hs : (unpackPivot payload).eval values shifted = BitVec.ofNat w (PaddedDense.code x) := by
    simp only [unpackPivot,shifted,Program.eval,Op.eval,WordArithmeticProgram.Op.eval,
      snoc_old (n:=n) (k:=0),snoc_fresh (n:=n) (k:=0),snoc_fresh (n:=n) (k:=1),
      old_zero,Nat.reduceLT,↓reduceDIte]
    rw [hin, show QRACMConcretePivotWord.packed (some x) = PaddedDense.code x+1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ hw (by omega)]
    simp
  simpa only [packedPivotBits, Program.eval_append, PaddedDense.digits_code] using
    pivotBitsCode_correct shifted x.length ((unpackPivot payload).eval values)
      (PaddedDense.code x) hx h2 hs

theorem packedPivotBits_steps {w n : ℕ} (payload : Fin n) (count : ℕ) :
    (packedPivotBits (w:=w) payload count).code.steps=2*count+2 := by
  simp [packedPivotBits, unpackPivot, Program.steps_append, Program.steps, pivotBitsCode_steps, Nat.add_comm]

end
end PESS.QRACMPrepared
