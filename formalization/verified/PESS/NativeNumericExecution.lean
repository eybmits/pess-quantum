module

public import PESS.NumericSafeTrace

@[expose] public section

/-!
# Checked native execution of the numerical angle programs

The input is a three-integer rational pair, with its exact integer semantics.
No compiler-correctness or SafeTrace hypothesis is supplied by the caller.
The selected angle is evaluated by the literal integer program, lowered to
finite signed words, compiled to shared AIGs, then computed, copied and uncomputed
by the native circuit already defined in RawWordNative.
-/

namespace PESS.NativeNumericExecution

open RawProgram RawNumeric RawNumericProgram NumericSafeTrace RawWordLowering
open QuantumAlg AIGNative WordArithmeticProgram

instance angleWidthNeZero (p b : ℕ) : NeZero (angleWidth p b) :=
  ⟨(angleWidth_pos p b).ne'⟩

def builder {n : ℕ} (p : ℕ) (beta : Bool) (x : PairRegs n) : Build n Fin :=
  if beta then RawAngleProgram.betaRounded p x else RawAngleProgram.alphaRounded p x

def integerAngle (p : ℕ) (beta : Bool) (a : Pair) : ℤ :=
  if beta then RawNumericAngles.betaRounded p a else RawNumericAngles.alphaRounded p a

theorem builder_correct {n : ℕ} (p : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) :
    (builder p beta x).code.eval v (builder p beta x).result = integerAngle p beta a := by
  cases beta
  · exact RawAngleProgram.alphaRounded_correct p x v a hx
  · exact RawAngleProgram.betaRounded_correct p x v a hx

theorem builder_safe {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hnorm : NumericClipping.normSquare a.value ≤ 4 / 9) :
    SafeTrace (angleWidth p b) (builder p beta x).code v := by
  cases beta
  · exact alphaRounded_safe p b x v a hx ha hnorm le_rfl
  · exact betaRounded_safe p b x v a hx ha hnorm le_rfl

theorem builder_steps {n : ℕ} (p : ℕ) (beta : Bool) (x : PairRegs n) :
    (builder p beta x).code.steps ≤ 2 * p ^ 2 + 32 * p + 27 := by
  cases beta
  · exact (RawAngleProgram.alphaRounded_steps p x).le
  · change (RawAngleProgram.betaRounded p x).code.steps ≤ _
    rw [RawAngleProgram.betaRounded_steps]
    omega

def outputs {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n) :
    Fin (angleWidth p b) → Fin (builder p beta x).out × Fin (angleWidth p b) :=
  fun j => ((builder p beta x).result, j)

noncomputable def circuit {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n) :=
  RawWordNative.native (builder p beta x).code (outputs p b beta x)

/-- Exact source integer semantics represented by the compiled finite words. -/
theorem compiled_value {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hnorm : NumericClipping.normSquare a.value ≤ 4 / 9) :
    (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code.eval
      (fun j => SignedWord.encode (angleWidth p b) (v j))
      ((RawWordNative.lowered (angleWidth p b) (builder p beta x).code).registers
        (builder p beta x).result) =
      SignedWord.encode (angleWidth p b) (integerAngle p beta a) := by
  rw [RawWordNative.source_output _ v (builder_safe p b beta x v a hx ha hnorm)]
  rw [builder_correct p beta x v a hx]

/-- Explicit polynomial native gate-event bound in precision and operand width. -/
theorem circuit_event_bound {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n) :
    (circuit p b beta x).eventCost.card ≤
      12 * (n * angleWidth p b + 1 +
        559 * (angleWidth p b + 1) ^ 2 * (2 * p ^ 2 + 32 * p + 27)) +
      2 * angleWidth p b := by
  have h := RawWordNative.native_event_bound (builder p beta x).code (outputs p b beta x)
  have hs := builder_steps p beta x
  unfold circuit
  exact h.trans (by gcongr)

/-- Basis-state native execution of the actual angle program. Arithmetic
workspace and input bits are restored, and all selected output bits are exact. -/
theorem circuit_refines {n : ℕ} (p b : ℕ) (beta : Bool) (x : PairRegs n)
    (v : Fin n → ℤ) (a : Pair) (hx : x.Represents v a) (ha : PairBound b a)
    (hnorm : NumericClipping.normSquare a.value ≤ 4 / 9)
    (state : BooleanCompiler.State (n * angleWidth p b +
      3 * (compiled (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code).aig.decls.size +
      angleWidth p b))
    (hin : ∀i : Fin (n * angleWidth p b), BooleanCompiler.read (inputWire (by omega) i) state =
      assignment (fun j => SignedWord.encode (angleWidth p b) (v j)) i)
    (hclean : BooleanCompiler.CleanFrom (n * angleWidth p b)
      (3 * (compiled (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code).aig.decls.size) state) :
    ∃after : BooleanCompiler.State (n * angleWidth p b +
      3 * (compiled (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code).aig.decls.size +
      angleWidth p b),
      (circuit p b beta x).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i, i.val < n * angleWidth p b +
        3 * (compiled (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code).aig.decls.size →
        BooleanCompiler.read i after = BooleanCompiler.read i state) ∧
      (∀j : Fin (angleWidth p b),
        let target := (refOutput
          (compiled (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code).aig
          (WordArithmeticNative.refs (RawWordNative.lowered (angleWidth p b) (builder p beta x).code).code
            (RawWordNative.outputBits (builder p beta x).code (outputs p b beta x))) j).target
        BooleanCompiler.read target after =
          (BooleanCompiler.read target state ^^
            (SignedWord.encode (angleWidth p b) (integerAngle p beta a)).getLsbD j.val)) := by
  obtain ⟨_, after, hc, hr, ho⟩ := RawWordNative.native_refines
    (builder p beta x).code (outputs p b beta x) v
    (builder_safe p b beta x v a hx ha hnorm) state hin hclean
  refine ⟨after, hc, hr, ?_⟩
  intro j
  simpa only [outputs, builder_correct p beta x v a hx] using ho j

end PESS.NativeNumericExecution
