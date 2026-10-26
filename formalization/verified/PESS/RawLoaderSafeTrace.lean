module

public import PESS.CoefficientProgramSafe
public import PESS.RawLoaderProgram

@[expose] public section

open scoped BigOperators

namespace PESS.RawLoaderSafeTrace

open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace

/-- One public width covers coefficient evaluation, angle evaluation, and the
finite output-angle word. -/
def loaderWidth {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) : ℕ :=
  CoefficientProgramSafe.paddedWidth p B R d a +
    angleWidth p (NumericOperandBounds.amplitudeBits p B m (∏ i, d i)) +
    QuantumAngleEncoding.width p

theorem loaderWidth_pos {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    0 < loaderWidth p B R d a := by
  have h := CoefficientProgramSafe.paddedWidth_pos p B R d a
  unfold loaderWidth
  omega

@[simp] theorem offset_ringOnly {n : ℕ} (p : ℕ) (i : Fin n) :
    RingOnly (RawLoaderProgram.offsetProgram p i).code := by
  simp [RawLoaderProgram.offsetProgram, RingOnly]

/-- Every signed observation is legal in the actual frequency-to-alpha-word
integer program. No intermediate value is supplied by the caller. -/
theorem alpha_safe {w n m q R : ℕ} [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val)
    (hw : loaderWidth p B R d a ≤ w) :
    SafeTrace w (RawLoaderProgram.alpha p B d a index).code v := by
  let source := RawCoefficientProgram.padded p B d a index
  let raw := RawNumericCoefficient.padded p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hs := CoefficientProgramSafe.padded_safe (w := w) p B hB d a index v j hj
    (by unfold loaderWidth at hw; omega)
  have hrep := RawCoefficientProgram.padded_correct p B d a index v j hj
  have hb := RawNumericBounds.padded_registers p B hB (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hn : NumericClipping.normSquare raw.value ≤ 4 / 9 := by
    rw [show raw.value = NumericClipping.padded p B d a j from RawNumericCoefficient.padded_value _ _ _ _ _ _]
    exact RawLoaderProgram.padded_rational_bound p B d a j
  have ha := NumericSafeTrace.alphaRounded_safe (w := w) p
    (NumericOperandBounds.amplitudeBits p B m (∏ i, d i)) source.result (source.code.eval v)
    raw hrep hb hn (by unfold loaderWidth at hw; omega)
  simp only [RawLoaderProgram.alpha, source, Build.append, safe_append]
  refine ⟨hs, ha, ?_⟩
  apply ringOnly_safe
  simp

/-- The same exact finite-word guarantee for the beta angle. -/
theorem beta_safe {w n m q R : ℕ} [NeZero q] (p B : ℕ) (hB : 0 < B)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (index : Fin n)
    (v : Fin n → ℤ) (j : Fin R) (hj : v index = j.val)
    (hw : loaderWidth p B R d a ≤ w) :
    SafeTrace w (RawLoaderProgram.beta p B d a index).code v := by
  let source := RawCoefficientProgram.padded p B d a index
  let raw := RawNumericCoefficient.padded p B (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hs := CoefficientProgramSafe.padded_safe (w := w) p B hB d a index v j hj
    (by unfold loaderWidth at hw; omega)
  have hrep := RawCoefficientProgram.padded_correct p B d a index v j hj
  have hb := RawNumericBounds.padded_registers p B hB (Nat.pos_of_ne_zero (NeZero.ne q)) d a j
  have hn : NumericClipping.normSquare raw.value ≤ 4 / 9 := by
    rw [show raw.value = NumericClipping.padded p B d a j from RawNumericCoefficient.padded_value _ _ _ _ _ _]
    exact RawLoaderProgram.padded_rational_bound p B d a j
  have ha := NumericSafeTrace.betaRounded_safe (w := w) p
    (NumericOperandBounds.amplitudeBits p B m (∏ i, d i)) source.result (source.code.eval v)
    raw hrep hb hn (by unfold loaderWidth at hw; omega)
  simp only [RawLoaderProgram.beta, source, Build.append, safe_append]
  refine ⟨hs, ha, ?_⟩
  apply ringOnly_safe
  simp

end PESS.RawLoaderSafeTrace
