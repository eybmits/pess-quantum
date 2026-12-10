import Mathlib.Data.Nat.Size
import Analysis.FiniteAbelianArithmetic

/-! A trace bound for all divisions and comparisons in the emitted integer
coefficient evaluator. Pure ring operations are valid modulo the word size. -/
namespace PESS.FiniteAbelianArithmetic
open RawProgram RawNumeric RawNumericProgram CoefficientSafeTrace CoefficientProgramSafe NumericSafeTrace RawWordLowering
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def scalarBits (c : Scalar) := c.denominator.size+c.numerator.natAbs.size
def literalBits (x : Pair) := x.denominator.size+x.re.natAbs.size+x.im.natAbs.size

private theorem to_bound (n b : ℕ) (h : n.size≤b) : n≤2^b :=
  (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) h)

private theorem scalar_fits (c : Scalar) : ScalarBound (scalarBits c) c :=
  ⟨to_bound _ _ (by unfold scalarBits; omega),to_bound _ _ (by unfold scalarBits; omega)⟩

private theorem literal_fits (x : Pair) : PairBound (literalBits x) x :=
  ⟨to_bound _ _ (by unfold literalBits; omega),to_bound _ _ (by unfold literalBits; omega),
    to_bound _ _ (by unfold literalBits; omega)⟩

namespace Expr
variable {k n : ℕ}

/-- Width is additive over the expression, including products and sums.
The character kernel has polynomial width in precision and modulus length. -/
def width (R : Fin k → ℕ) : Expr k → ℕ
  | .literal z => literalBits z + 1
  | .root p q a _ i => residueWidth q a (R i) + NumericOperandBounds.characterBits p q
  | .scale c x => scalarBits c + width R x
  | .binary .plus x y => width R x+width R y+1
  | .binary (.times p) x y => width R x+width R y+p+3

theorem bounded (e : Expr k) (s R : Fin k → ℕ) : PairBound (width R e) (eval s e) := by
  induction e with
  | literal z => exact pairBound_mono (literal_fits z) (Nat.le_succ _)
  | root p q a h i =>
    apply pairBound_mono (RawNumericBounds.character_registers p q (a*s i%q) h (Nat.mod_lt _ h).le)
    exact Nat.le_add_left _ _
  | scale c x ih => exact pairBound_scale (scalar_fits c) ih
  | binary op x y ihx ihy =>
    cases op with
    | plus => exact pairBound_add ihx ihy
    | times p =>
      exact pairBound_mono (pairBound_rounded p (pairBound_mul ihx ihy)) (by simp only [width]; omega)

attribute [local irreducible] RingOnly SafeTrace RawNumericProgram.character RawCoefficientProgram.residue

theorem safe (e : Expr k) (indices : Fin k → Fin n) (v : Fin n → ℤ) (s R : Fin k → ℕ)
    (inputs : ∀ i,v (indices i)=s i) (range : ∀ i,s i<R i) (w : ℕ) (adequate : width R e≤w) :
    SafeTrace w (e.compile indices).code v := by
  induction e generalizing n with
  | literal x => exact ringOnly_safe _ (pairConstant_ringOnly ..) _
  | root p q a h i =>
    let r := RawCoefficientProgram.residue q a (indices i)
    simp only [compile, Build.append, safe_append]
    exact ⟨residue_safe q a (R i) h _ v _ (inputs i) (range i) (by simp only [width] at adequate; omega),
      ringOnly_safe _ (character_ringOnly p q r.result) _⟩
  | scale c x ih =>
    let b := compile x indices
    simp only [compile,Build.append,safe_append]
    exact ⟨ih indices v inputs (by simp only [width] at adequate; omega),
      ringOnly_safe _ (pairScaleConstant_ringOnly c b.result) _⟩
  | binary op x y ihx ihy =>
    let a := compile x indices
    let js := fun i => Fin.castLE a.code.le (indices i)
    let b := compile y js
    have hi (i : Fin k) : a.code.eval v (js i)=s i := (a.code.eval_prefix v (indices i)).trans (inputs i)
    have hxy : width R x+width R y ≤ w := by cases op <;> simp only [width] at adequate <;> omega
    have hx := ihx indices v inputs (by omega)
    have hy := ihy js (a.code.eval v) hi (by omega)
    simp only [compile,Build.append,safe_append]
    refine ⟨hx,hy,?_⟩
    cases op with
    | plus => exact ringOnly_safe _ (pairAdd_ringOnly ..) _
    | times p =>
      exact pairMulRounded_safe p (x.width R) (y.width R) (a.result.lift b.code) b.result
        (b.code.eval (a.code.eval v)) (eval s x) (eval s y)
        (a.result.lift_represents b.code (a.code.eval v) _ (x.correct indices v s inputs))
        (y.correct js (a.code.eval v) s hi) (x.bounded s R) (y.bounded s R) adequate

end Expr
end PESS.FiniteAbelianArithmetic
