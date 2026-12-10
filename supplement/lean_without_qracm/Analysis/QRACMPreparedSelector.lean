import Analysis.QRACMPreparedWords
import PESS.WordArithmeticNative

/-!
# Reversible selection of the smaller rounded half coefficient

The four signed numerators have the same binary scale. Squaring in the
widened register gives the exact nonnegative scores. The unsigned
comparison implements the tie rule and the zero-mode override.
-/

namespace PESS.QRACMPrepared

open WordArithmeticProgram QuantumAlg AIGNative

noncomputable section

variable (w : ℕ)

def selectorProgram : Program w 5 17 :=
  .step (.multiply 0 0) <|
  .step (.multiply 1 1) <|
  .step (.multiply 2 2) <|
  .step (.multiply 3 3) <|
  .step (.add 5 6) <|
  .step (.add 7 8) <|
  .step (.less 10 9) <|
  .step (.const 0) <|
  .step (.equal 4 12) <|
  .step (.equal 11 12) <|
  .step (.const 1) <|
  .step (.select 13 15 14) (.done 17)

def selectorInput (x y : PaperWindowCompare.Pair) (k : ℕ) : Fin 5 → BitVec w :=
  ![BitVec.ofInt w x.1, BitVec.ofInt w x.2, BitVec.ofInt w y.1, BitVec.ofInt w y.2, BitVec.ofNat w k]

def selectorBit (x y : PaperWindowCompare.Pair) (k : ℕ) : Bool :=
  decide (k = 0 ∨ PaperWindowCompare.score x ≤ PaperWindowCompare.score y)

private theorem selector_eval (x y : PaperWindowCompare.Pair) (k : ℕ) :
    (selectorProgram w).eval (selectorInput w x y k) 16 =
      if (booleanWord w (BitVec.ofNat w k == 0)).getLsbD 0 then 1
      else booleanWord w (booleanWord w ((BitVec.ofInt w (PaperWindowCompare.score y)).ult
        (BitVec.ofInt w (PaperWindowCompare.score x))) == 0) := by
  have h (z : PaperWindowCompare.Pair) :
      BitVec.ofInt w z.1 * BitVec.ofInt w z.1 + BitVec.ofInt w z.2 * BitVec.ofInt w z.2 =
        BitVec.ofInt w (PaperWindowCompare.score z) := by
    rw [PaperWindowCompare.score, pow_two, pow_two, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_mul]
  change (if (booleanWord w (BitVec.ofNat w k == 0)).getLsbD 0 then (1 : BitVec w)
    else booleanWord w (booleanWord w
      ((BitVec.ofInt w y.1 * BitVec.ofInt w y.1 + BitVec.ofInt w y.2 * BitVec.ofInt w y.2).ult
        (BitVec.ofInt w x.1 * BitVec.ofInt w x.1 + BitVec.ofInt w x.2 * BitVec.ofInt w x.2)) == 0)) = _
  rw [h,h]

variable [NeZero w]

omit [NeZero w] in
private theorem score_toNat (x : PaperWindowCompare.Pair)
    (hx : PaperWindowCompare.score x < (2 : ℤ)^w) :
    ((BitVec.ofInt w (PaperWindowCompare.score x)).toNat : ℤ) = PaperWindowCompare.score x := by
  have h0 : 0 ≤ PaperWindowCompare.score x := by unfold PaperWindowCompare.score; positivity
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by exact_mod_cast hx), Int.toNat_of_nonneg h0]

/-- The selected bit agrees with the exact score order even at ties. -/
theorem selectorProgram_correct (x y : PaperWindowCompare.Pair) (k : ℕ) (hk : k < 2 ^ w)
    (hx : PaperWindowCompare.score x < (2 : ℤ)^w) (hy : PaperWindowCompare.score y < (2 : ℤ)^w) :
    (selectorProgram w).eval (selectorInput w x y k) 16 = booleanWord w (selectorBit x y k) := by
  have hlt : ((BitVec.ofInt w (PaperWindowCompare.score y)).ult
        (BitVec.ofInt w (PaperWindowCompare.score x))) =
        decide (PaperWindowCompare.score y < PaperWindowCompare.score x) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
    have hc : ((BitVec.ofInt w (PaperWindowCompare.score y)).toNat : ℤ) <
        ((BitVec.ofInt w (PaperWindowCompare.score x)).toNat : ℤ) ↔
          PaperWindowCompare.score y < PaperWindowCompare.score x := by
      rw [score_toNat w x hx, score_toNat w y hy]
    exact_mod_cast hc
  have hz : (BitVec.ofNat w k == 0) = decide (k = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt hk]
  have hw := NeZero.pos w
  rw [selector_eval, hlt, hz]
  by_cases hk' : k = 0 <;> by_cases hc : PaperWindowCompare.score x ≤ PaperWindowCompare.score y
  all_goals simp [booleanWord, selectorBit, hk',hc,not_lt.mpr, lt_of_not_ge, hw]

def selectorOutput : Fin 1 → Fin 17 × Fin w := fun _ => (16,⟨0,NeZero.pos w⟩)

abbrev selectorGraph := compiled (selectorProgram w)
abbrev selectorPhysicalBits := 5*w + 3*(selectorGraph w).aig.decls.size+1

def selectorCircuit := WordArithmeticNative.native (selectorProgram w) (selectorOutput w)

theorem selectorCircuit_refines (x y : PaperWindowCompare.Pair) (k : ℕ) (hk : k < 2 ^ w)
    (hx : PaperWindowCompare.score x < (2 : ℤ)^w) (hy : PaperWindowCompare.score y < (2 : ℤ)^w)
    (s : BooleanCompiler.State (selectorPhysicalBits w))
    (hin : ∀ i : Fin (5*w), BooleanCompiler.read (inputWire (by unfold selectorPhysicalBits; omega) i) s =
      assignment (selectorInput w x y k) i)
    (hclean : BooleanCompiler.CleanFrom (5*w) (3*(selectorGraph w).aig.decls.size) s) :
    (selectorCircuit w).eventCost.card ≤ 12*(5*w+1+516*(w+1)^2)+2 ∧
    ∃ t : BooleanCompiler.State (selectorPhysicalBits w),
      (selectorCircuit w).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm s)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm t) ∧
      (∀ i, i.val < 5*w+3*(selectorGraph w).aig.decls.size →
        BooleanCompiler.read i t = BooleanCompiler.read i s) ∧
      let target := (refOutput (selectorGraph w).aig
        (WordArithmeticNative.refs (selectorProgram w) (selectorOutput w)) 0).target
      BooleanCompiler.read target t = (BooleanCompiler.read target s ^^ selectorBit x y k) := by
  obtain ⟨hb,t,ha,hr,ho⟩ := WordArithmeticNative.native_refines (selectorProgram w)
    (selectorOutput w) (selectorInput w x y k) s hin hclean
  refine ⟨?_,t,ha,hr,?_⟩
  · have hs : (selectorProgram w).steps = 12 := rfl
    rw [hs] at hb
    exact hb.trans_eq (by ring)
  · have hp := selectorProgram_correct w x y k hk hx hy
    have hb (b : Bool) : (booleanWord w b).getLsbD 0 = b := by
      cases b <;> simp [booleanWord, NeZero.pos w]
    simpa only [selectorOutput, hp, hb] using ho (0 : Fin 1)

/-- Physical bits of the same compiled selector, including scratch and target. -/
theorem selectorPhysicalBits_bound : selectorPhysicalBits w ≤ 20*w+4+1548*(w+1)^2 := by
  have h := compiled_size (selectorProgram w)
  have hc := (selectorProgram w).cost_bound
  have hs : (selectorProgram w).steps = 12 := rfl
  rw [hs] at hc
  unfold selectorPhysicalBits selectorGraph
  nlinarith only [h,hc]

variable {q : ℕ} [NeZero q]

def numeratorWidth (p : ℕ) (ws : List ℕ) : ℕ :=
  PaperWindowFactorsNative.width (q:=q) p (fun _ : Fin ws.length => 2)

def wordSelectorWidth (n p : ℕ) (left right : List ℕ) : ℕ :=
  n + 2 * (numeratorWidth (q:=q) p left + numeratorWidth (q:=q) p right) + 1

instance wordSelectorWidthNZ (n p : ℕ) (left right : List ℕ) :
    NeZero (wordSelectorWidth (q:=q) n p left right) :=
  ⟨by unfold wordSelectorWidth; omega⟩

private theorem bounded_score {s w : ℕ} (a b : BitVec s) (hs : 0 < s) (h : 2*s < w) :
    PaperWindowCompare.score (a.toInt,b.toInt) < (2 : ℤ)^w := by
  unfold PaperWindowCompare.score
  simp only [pow_two]
  have ha := BitVec.toInt_mul_toInt_le (x:=a) (y:=a)
  have hb := BitVec.toInt_mul_toInt_le (x:=b) (y:=b)
  calc
    _ ≤ 2 * (2 : ℤ)^(s*2-2) := by linarith
    _ = (2 : ℤ)^((s*2-2)+1) := by rw [pow_succ]; ring
    _ < _ := pow_lt_pow_right₀ (by decide) (by omega)

/-- The native rounded factor outputs always fit the widened scoring word. -/
theorem wordScore_bound (p : ℕ) (ws : List ℕ) (k : ZMod q) (w : ℕ)
    (h : 2 * numeratorWidth (q:=q) p ws < w) :
    PaperWindowCompare.score (wordDigits p ws k) < (2 : ℤ)^w := by
  have hd : (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).1).toInt =
      (wordDigits p ws k).1 ∧
      (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).2).toInt =
        (wordDigits p ws k).2 := by
    simpa only [numeratorWidth, wordDigits] using
      PaperWindowFactorsNative.signed_numerators p (fun _ : Fin ws.length => 2)
        (PivotAccess.residueWeights ws) k
  have hn : 0 < numeratorWidth (q:=q) p ws := by
    unfold numeratorWidth PaperWindowFactorsNative.width
    omega
  have h₂ := bounded_score
    (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).1)
    (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).2) hn h
  rw [hd.1,hd.2] at h₂
  exact h₂

theorem wordSelectorBit_eq (p : ℕ) (left right : List ℕ) (k : ZMod q) :
    selectorBit (wordDigits p left k) (wordDigits p right k) k.val =
      PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) k := by
  classical
  by_cases h : k = 0
  · simp [selectorBit, PaperWindowCompare.choose,h]
  · have hk : k.val ≠ 0 := fun hz => h ((ZMod.val_eq_zero k).mp hz)
    simp [selectorBit, PaperWindowCompare.choose,h,hk]

/-- No range side conditions remain for the actual compiled half factors. -/
theorem wordSelectorProgram_correct (n p : ℕ) (hq : q ≤ 2^n) (left right : List ℕ) (k : ZMod q) :
    let w := wordSelectorWidth (q:=q) n p left right
    (selectorProgram w).eval (selectorInput w (wordDigits p left k) (wordDigits p right k) k.val) 16 =
      booleanWord w (PaperWindowCompare.choose (wordDigits p left) (wordDigits p right) k) := by
  intro w
  have hw : n ≤ w := by unfold w wordSelectorWidth; omega
  have hk := k.val_lt.trans_le (hq.trans (Nat.pow_le_pow_right (by decide) hw))
  have hl : 2 * numeratorWidth (q:=q) p left < w := by unfold w wordSelectorWidth; omega
  have hr : 2 * numeratorWidth (q:=q) p right < w := by unfold w wordSelectorWidth; omega
  exact (selectorProgram_correct w _ _ k.val hk (wordScore_bound p left k w hl)
    (wordScore_bound p right k w hr)).trans (congrArg (booleanWord w) (wordSelectorBit_eq p left right k))

/-- Sign-extending the actual emitted half words yields the inputs used
by the selector, including negative real or imaginary numerators. -/
theorem wordSelector_signExtend (p : ℕ) (ws : List ℕ) (k : ZMod q) (w : ℕ)
    (h : numeratorWidth (q:=q) p ws ≤ w) :
    ((SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).1).signExtend w =
      BitVec.ofInt w (wordDigits p ws k).1) ∧
    ((SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).2).signExtend w =
      BitVec.ofInt w (wordDigits p ws k).2) := by
  have hd : (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).1).toInt =
      (wordDigits p ws k).1 ∧
      (SignedWord.encode (numeratorWidth (q:=q) p ws) (wordDigits p ws k).2).toInt =
        (wordDigits p ws k).2 := by
    simpa only [numeratorWidth, wordDigits] using
      PaperWindowFactorsNative.signed_numerators p (fun _ : Fin ws.length => 2)
        (PivotAccess.residueWeights ws) k
  have widened (x : ℤ)
      (hx : (SignedWord.encode (numeratorWidth (q:=q) p ws) x).toInt = x) :
      (SignedWord.encode (numeratorWidth (q:=q) p ws) x).signExtend w = BitVec.ofInt w x := by
    rw [← BitVec.ofInt_toInt (x:=(SignedWord.encode (numeratorWidth (q:=q) p ws) x).signExtend w),
      BitVec.toInt_signExtend_of_le h, hx]
  exact ⟨widened _ hd.1, widened _ hd.2⟩

end
end PESS.QRACMPrepared
