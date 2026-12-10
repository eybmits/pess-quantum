import Analysis.QRACMPreparedCoherentFourier
import PESS.WordArithmeticNative

/-!
# Reversible integer phase decoding

The logical phase erasure uses one integer rounding, followed by reduction
modulo `q` and XOR into the label. The finite-word program compiles this
operation to reversible native gates and restores all its own work wires.
-/

namespace PESS.QRACMPrepared

open QuantumPhaseBounds WordArithmeticProgram QuantumAlg AIGNative

noncomputable section

variable (q m n : ℕ) [NeZero q]

abbrev phaseDecoderWidth (m n : ℕ) := m + n + 2

/-- The arithmetic word holds the numerator of nearest-integer rounding,
the quotient, and its residue modulo `q`. -/
def phaseDecoderProgram : Program (phaseDecoderWidth m n) 1 9 :=
  .step (.const (BitVec.ofNat _ (2*q))) <|
  .step (.multiply 1 0) <|
  .step (.const (BitVec.ofNat _ (2^m))) <|
  .step (.add 2 3) <|
  .step (.const (BitVec.ofNat _ (2*2^m))) <|
  .step (.divide 4 5) <|
  .step (.const (BitVec.ofNat _ q)) <|
  .step (.remainder 6 7) (.done 9)

def phaseDecoderInput (y : ZMod (2 ^ m)) : Fin 1 → BitVec (phaseDecoderWidth m n) :=
  fun _ => BitVec.ofNat _ y.val

omit [NeZero q] in
private theorem phaseDecoderProgram_eval (y : ZMod (2 ^ m)) :
    (phaseDecoderProgram q m n).eval (phaseDecoderInput m n y) 8 =
      (((BitVec.ofNat _ (2*q) * BitVec.ofNat _ y.val + BitVec.ofNat _ (2^m)) /
        BitVec.ofNat _ (2*2^m)) % BitVec.ofNat _ q) := rfl

/-- There is no wraparound in the rounding numerator or the public constants. -/
theorem phaseDecoderProgram_correct (hq : q ≤ 2 ^ n) (y : ZMod (2 ^ m)) :
    (phaseDecoderProgram q m n).eval (phaseDecoderInput m n y) 8 =
      BitVec.ofNat _ ((decode (q:=q) y).val) := by
  have hw : 2 ^ phaseDecoderWidth m n = 4 * (2^n * 2^m) := by
    simp only [phaseDecoderWidth, pow_add]
    ring
  have hM : 0 < 2 ^ m := by positivity
  have hN : 0 < 2 ^ n := by positivity
  have hprod : 0 < 2 ^ n * 2 ^ m := Nat.mul_pos hN hM
  have hMprod : 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.le_mul_of_pos_left _ hN
  have hNprod : 2 ^ n ≤ 2 ^ n * 2 ^ m := Nat.le_mul_of_pos_right _ hM
  have hy : y.val < 2 ^ m := y.val_lt
  have hmul : 2*q*y.val ≤ 2*(2^n*2^m) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hq hy.le)
  have hsum : 2*q*y.val + 2^m < 2 ^ phaseDecoderWidth m n := by omega
  have h2q : 2*q < 2 ^ phaseDecoderWidth m n := by omega
  have hqy : 2*q*y.val < 2 ^ phaseDecoderWidth m n := by omega
  have hzero : (decode (q:=q) y).val < 2 ^ phaseDecoderWidth m n := by
    have H := (decode (q:=q) y).val_lt
    omega
  rw [phaseDecoderProgram_eval]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2q, Nat.mod_eq_of_lt hqy, Nat.mod_eq_of_lt hsum,
    Nat.mod_eq_of_lt hzero, Nat.mod_eq_of_lt (by omega : y.val < 2 ^ phaseDecoderWidth m n),
    Nat.mod_eq_of_lt (by omega : 2^m < 2 ^ phaseDecoderWidth m n),
    Nat.mod_eq_of_lt (by omega : 2*2^m < 2 ^ phaseDecoderWidth m n),
    Nat.mod_eq_of_lt (by omega : q < 2 ^ phaseDecoderWidth m n)]
  simp [decode, roundedIndex, ZMod.val_natCast]

def phaseDecoderOutputs : Fin n → Fin 9 × Fin (phaseDecoderWidth m n) :=
  fun i => (8, Fin.castLE (by unfold phaseDecoderWidth; omega) i)

abbrev phaseDecoderGraph := compiled (phaseDecoderProgram q m n)

abbrev phaseDecoderPhysicalBits :=
  1 * phaseDecoderWidth m n + 3 * (phaseDecoderGraph q m n).aig.decls.size + n

noncomputable def phaseDecoderCircuit :=
  WordArithmeticNative.native (phaseDecoderProgram q m n) (phaseDecoderOutputs m n)

/-- The literal native gates XOR the decoded residue into an arbitrary
label, preserving the original time word and restoring all work wires. -/
theorem phaseDecoderCircuit_refines (hq : q ≤ 2 ^ n) (y : ZMod (2 ^ m))
    (s : BooleanCompiler.State (phaseDecoderPhysicalBits q m n))
    (hin : ∀ i : Fin (1 * phaseDecoderWidth m n),
      BooleanCompiler.read (inputWire (by unfold phaseDecoderPhysicalBits; omega) i) s =
        assignment (phaseDecoderInput m n y) i)
    (hclean : BooleanCompiler.CleanFrom (1 * phaseDecoderWidth m n)
      (3 * (phaseDecoderGraph q m n).aig.decls.size) s) :
    (phaseDecoderCircuit q m n).eventCost.card ≤
      12 * (phaseDecoderWidth m n + 1 + 344 * (phaseDecoderWidth m n + 1)^2) + 2*n ∧
    ∃ t : BooleanCompiler.State (phaseDecoderPhysicalBits q m n),
      (phaseDecoderCircuit q m n).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm s)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm t) ∧
      (∀ i, i.val < 1 * phaseDecoderWidth m n + 3 * (phaseDecoderGraph q m n).aig.decls.size →
        BooleanCompiler.read i t = BooleanCompiler.read i s) ∧
      (∀ j : Fin n,
        let target := (refOutput (phaseDecoderGraph q m n).aig
          (WordArithmeticNative.refs (phaseDecoderProgram q m n) (phaseDecoderOutputs m n)) j).target
        BooleanCompiler.read target t = (BooleanCompiler.read target s ^^
          (residueName n (decode (q:=q) y)).getLsbD j.val)) := by
  obtain ⟨hb,t,ha,hr,ho⟩ := WordArithmeticNative.native_refines (phaseDecoderProgram q m n)
    (phaseDecoderOutputs m n) (phaseDecoderInput m n y) s hin hclean
  refine ⟨?_,t,ha,hr,?_⟩
  · have hs : (phaseDecoderProgram q m n).steps = 8 := rfl
    rw [hs] at hb
    exact hb.trans_eq (by ring)
  · intro j
    have h := ho j
    simp only [phaseDecoderOutputs, Fin.val_castLE, phaseDecoderProgram_correct q m n hq y] at h
    have hj : j.val < phaseDecoderWidth m n := by
      have := j.isLt
      unfold phaseDecoderWidth
      omega
    have he : (BitVec.ofNat (phaseDecoderWidth m n) (decode (q:=q) y).val).getLsbD j.val =
        (residueName n (decode (q:=q) y)).getLsbD j.val := by
      simp only [residueName, BitVec.getLsbD_ofNat, hj, j.isLt, decide_true, Bool.true_and]
    rw [he] at h
    exact h

omit [NeZero q] in
/-- Quadratic allocated scratch bound for the same circuit. -/
theorem phaseDecoderPhysicalBits_bound : phaseDecoderPhysicalBits q m n ≤
    4 * phaseDecoderWidth m n + 3 + 1032 * (phaseDecoderWidth m n + 1)^2 + n := by
  have h := compiled_size (phaseDecoderProgram q m n)
  have hc := (phaseDecoderProgram q m n).cost_bound
  have hs : (phaseDecoderProgram q m n).steps = 8 := rfl
  rw [hs] at hc
  unfold phaseDecoderPhysicalBits phaseDecoderGraph
  nlinarith only [h,hc]

end
end PESS.QRACMPrepared
