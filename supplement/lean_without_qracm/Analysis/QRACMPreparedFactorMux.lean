import Analysis.QRACMPreparedCoefficientAngle

/-! Native selection of the exact rational-factor words that feed the
combined coefficient and angle compiler. -/
namespace PESS.QRACMPrepared

open WordArithmeticProgram QuantumAlg RawNumeric RawWordLowering WindowCappedPivot

noncomputable section

set_option maxHeartbeats 1500000

private def dcNumerator (q : ℕ) (left right : List ℕ) : ℤ :=
  (2:ℤ)^left.length*(2:ℤ)^right.length-q

/-- The selected half's two signed numerators are multiplexed together with
the distinguished DC numerator and the appropriate public denominator. -/
def preparedFactorMux (w q p : ℕ) (left right : List ℕ) : Program w 7 18 :=
  .step (.const 0) <|
  .step (.equal 4 7) <|
  .step (.const (BitVec.ofInt w (dcNumerator q left right))) <|
  .step (.const (BitVec.ofNat w (2^right.length))) <|
  .step (.const (BitVec.ofNat w (2^PaperWindowFactors.bits p))) <|
  .step (.select 5 0 2) <|
  .step (.select 5 1 3) <|
  .step (.select 8 9 12) <|
  .step (.select 8 7 13) <|
  .step (.select 8 10 11) <|
  .step (.equal 6 5) <|
  .done _

variable {q : ℕ} [NeZero q]

/-- Inputs arrive from the two compiled factor products and their compiled
selector. The side bit belongs to the original coherent sector. -/
def preparedFactorMuxInput (w p : ℕ) (left right : List ℕ) (z : Half q) : Fin 7 → BitVec w :=
  let x := wordDigits p left z.2
  let y := wordDigits p right z.2
  ![BitVec.ofInt w x.1,BitVec.ofInt w x.2,BitVec.ofInt w y.1,BitVec.ofInt w y.2,
    BitVec.ofNat w z.2.val,booleanWord w (PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2),
    booleanWord w z.1]

def preparedFactorMuxRegisters : Fin 4 → Fin 18 := ![14,15,16,17]

theorem preparedFactorMux_correct (w p : ℕ) [NeZero w] (left right : List ℕ) (z : Half q) (hk : z.2.val<2^w) :
    (fun j => (preparedFactorMux w q p left right).eval (preparedFactorMuxInput w p left right z)
      (preparedFactorMuxRegisters j)) =
      (fun j => SignedWord.encode w (coefficientAngleInput p left right z j)) := by
  let a := wordDigits p left z.2
  let b := wordDigits p right z.2
  let chosen := PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) z.2
  have low (b : Bool) : (booleanWord w b).getLsbD 0=b := by cases b <;> simp [booleanWord,NeZero.pos w]
  have zero : (BitVec.ofNat w z.2.val == 0) = decide (z.2=0) := by
    change (BitVec.ofNat w z.2.val == BitVec.ofNat w 0)=_
    rw [RankRecoveryWordProgram.nat_eq _ _ hk (by positivity)]
    simp only [ZMod.val_eq_zero]
  have char (x y : Bool) : (booleanWord w x == booleanWord w y)=decide (x=y) := by
    cases x <;> cases y <;> simp [booleanWord,NeZero.ne w]
  have hs : selectorBit (wordDigits p left z.2) (wordDigits p right z.2) z.2.val = chosen :=
    wordSelectorBit_eq p left right z.2
  funext j
  fin_cases j
  · change (if (booleanWord w (BitVec.ofNat w z.2.val == 0)).getLsbD 0 then
      BitVec.ofInt w (dcNumerator q left right)
      else if (booleanWord w chosen).getLsbD 0 then BitVec.ofInt w a.1 else BitVec.ofInt w b.1) =
        SignedWord.encode w (rawPreparedFactor p left right z.2).re
    rw [low,low,zero]
    by_cases h : z.2=0
    · simp [rawPreparedFactor,h,dcNumerator,SignedWord.encode]
    · cases e : chosen <;> (simp [rawPreparedFactor,h,hs,e,SignedWord.encode,a,b]; rfl)
  · change (if (booleanWord w (BitVec.ofNat w z.2.val == 0)).getLsbD 0 then 0
      else if (booleanWord w chosen).getLsbD 0 then BitVec.ofInt w a.2 else BitVec.ofInt w b.2) =
        SignedWord.encode w (rawPreparedFactor p left right z.2).im
    rw [low,low,zero]
    by_cases h : z.2=0
    · simp [rawPreparedFactor,h,SignedWord.encode]
    · cases e : chosen <;> (simp [rawPreparedFactor,h,hs,e,SignedWord.encode,a,b]; rfl)
  · change (if (booleanWord w (BitVec.ofNat w z.2.val == 0)).getLsbD 0 then BitVec.ofNat w (2^right.length)
      else BitVec.ofNat w (2^PaperWindowFactors.bits p)) =
        SignedWord.encode w ((rawPreparedFactor p left right z.2).denominator:ℤ)
    rw [low,zero]
    by_cases h : z.2=0
    · simp [rawPreparedFactor,h,SignedWord.encode]
      rw [← (show ((2^right.length:ℕ):ℤ) = 2^right.length by push_cast; rfl),BitVec.ofInt_natCast]
    · cases e : chosen <;> (simp [rawPreparedFactor,h,hs,e,SignedWord.encode]; rfl)
  · change booleanWord w (booleanWord w z.1 == booleanWord w chosen) =
      SignedWord.encode w (if (decide (z.1=chosen) : Bool) then 1 else 0)
    rw [char]
    by_cases h : z.1=chosen <;> simp [h,booleanWord,SignedWord.encode]

private def preparedFactorMuxOutputs (w : ℕ) (j : Fin 4 × Fin w) : Fin 18 × Fin w :=
  (preparedFactorMuxRegisters j.1,j.2)

def nativePreparedFactorMux (w q p : ℕ) [NeZero w] (left right : List ℕ) :=
  WordArithmeticNative.native (preparedFactorMux w q p left right)
    (fun i => preparedFactorMuxOutputs w (finProdFinEquiv.symm i))

theorem nativePreparedFactorMux_events (w q p : ℕ) [NeZero w] (left right : List ℕ) :
    (nativePreparedFactorMux w q p left right).eventCost.card ≤ 12*(w*7+1+473*(w+1)^2)+8*w := by
  have h := WordArithmeticNative.native_event_bound (preparedFactorMux w q p left right)
    (fun i => preparedFactorMuxOutputs w (finProdFinEquiv.symm i))
  have hs : (preparedFactorMux w q p left right).steps=11 := rfl
  rw [hs] at h
  exact h.trans_eq (by ring)

end
end PESS.QRACMPrepared
