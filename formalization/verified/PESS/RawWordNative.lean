module

public import PESS.RawWordLowering

@[expose] public section

/-!
# Complete integer-program to native-circuit refinement

The only semantic hypothesis is the explicit range/divisor contract along
the actual integer execution. The circuit itself is the literal shared AIG
compilation, with signed operations expanded to unsigned instructions.
-/

namespace PESS.RawWordNative

open WordArithmeticProgram RawWordLowering QuantumAlg AIGNative

variable {w n k r : ℕ} [NeZero w]

def lowered (w : ℕ) (p : RawProgram.Program n k) := lower (w := w) p (fun i => i)

def outputBits (p : RawProgram.Program n k) (outputs : Fin r → Fin k × Fin w) :
    Fin r → Fin (lowered w p).out × Fin w :=
  fun j => ((lowered w p).registers (outputs j).1, (outputs j).2)

noncomputable def native (p : RawProgram.Program n k) (outputs : Fin r → Fin k × Fin w) :=
  WordArithmeticNative.native (lowered w p).code (outputBits p outputs)

theorem source_output (p : RawProgram.Program n k) (values : Fin n → ℤ)
    (hsafe : SafeTrace w p values) (i : Fin k) :
    (lowered w p).code.eval (fun j => SignedWord.encode w (values j)) ((lowered w p).registers i) =
      SignedWord.encode w (p.eval values i) :=
  lower_correct (Nat.pos_of_ne_zero (NeZero.ne w)) p (fun i => i) values
    (fun j => SignedWord.encode w (values j)) (fun _ => rfl) hsafe i

theorem native_event_bound (p : RawProgram.Program n k) (outputs : Fin r → Fin k × Fin w) :
    (native p outputs).eventCost.card ≤
      12 * (n * w + 1 + 559 * (w + 1) ^ 2 * p.steps) + 2 * r := by
  have h := WordArithmeticNative.native_event_bound (lowered w p).code (outputBits p outputs)
  have hs : (lowered w p).code.steps ≤ 13 * p.steps := lower_steps p (fun i => i)
  have hm := Nat.mul_le_mul_left (43 * (w + 1) ^ 2) hs
  unfold native
  nlinarith

/-- Complete native computation of selected source-integer bits. Inputs and
all arithmetic scratch bits return to their original values. -/
theorem native_refines (p : RawProgram.Program n k) (outputs : Fin r → Fin k × Fin w)
    (values : Fin n → ℤ) (hsafe : SafeTrace w p values)
    (x : BooleanCompiler.State (n * w + 3 * (compiled (lowered w p).code).aig.decls.size + r))
    (hin : ∀i : Fin (n * w), BooleanCompiler.read (inputWire (by omega) i) x =
      assignment (fun j => SignedWord.encode w (values j)) i)
    (hclean : BooleanCompiler.CleanFrom (n * w) (3 * (compiled (lowered w p).code).aig.decls.size) x) :
    (native p outputs).eventCost.card ≤
      12 * (n * w + 1 + 559 * (w + 1) ^ 2 * p.steps) + 2 * r ∧
    ∃y : BooleanCompiler.State (n * w + 3 * (compiled (lowered w p).code).aig.decls.size + r),
      (native p outputs).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm x)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm y) ∧
      (∀i : Fin (n * w + 3 * (compiled (lowered w p).code).aig.decls.size + r),
        i.val < n * w + 3 * (compiled (lowered w p).code).aig.decls.size →
          BooleanCompiler.read i y = BooleanCompiler.read i x) ∧
      (∀j : Fin r,
        BooleanCompiler.read (refOutput (compiled (lowered w p).code).aig
          (WordArithmeticNative.refs (lowered w p).code (outputBits p outputs)) j).target y =
        (BooleanCompiler.read (refOutput (compiled (lowered w p).code).aig
          (WordArithmeticNative.refs (lowered w p).code (outputBits p outputs)) j).target x ^^
          (SignedWord.encode w (p.eval values (outputs j).1)).getLsbD (outputs j).2.val)) := by
  obtain ⟨_, y, ha, hr, ho⟩ := WordArithmeticNative.native_refines (lowered w p).code
    (outputBits p outputs) (fun j => SignedWord.encode w (values j)) x hin hclean
  refine ⟨native_event_bound p outputs, y, ha, hr, ?_⟩
  intro j
  simpa only [outputBits, source_output p values hsafe] using ho j

end PESS.RawWordNative
