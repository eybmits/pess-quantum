module

public import PESS.RawLoaderSafeTrace
public import PESS.RawCoefficientCost

@[expose] public section

/-!
# Native circuits for the entire numerical Fourier source

Only the input frequency is supplied. All Fourier coefficients, clipping,
square roots, series, rounding and angle encoding are computed by the
literal integer program. The theorem instantiates every range contract
required by the finite-word compiler. Counts refer to the emitted circuit.
-/

open scoped BigOperators

namespace PESS.NativeLoaderExecution

open RawProgram RawNumericProgram RawWordLowering RawLoaderSafeTrace
open WordArithmeticProgram QuantumAlg AIGNative

variable {m q : ℕ}

instance widthNeZero (p B R : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    NeZero (loaderWidth p B R d a) := ⟨(loaderWidth_pos p B R d a).ne'⟩

def builder (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) : Build 1 Fin :=
  if beta then RawLoaderProgram.beta p B d a (0 : Fin 1)
  else RawLoaderProgram.alpha p B d a (0 : Fin 1)

def word {R : ℕ} (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (j : Fin R) : QuantumAngleCircuit.Word (QuantumAngleEncoding.width p) :=
  if beta then QuantumAngleEncoding.betaWord p (NumericClipping.padded p B d a j)
  else QuantumAngleEncoding.alphaWord p (NumericClipping.padded p B d a j)

theorem builder_correct [NeZero q] {R : ℕ} (p B : ℕ) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    (builder p B beta d a).code.eval (RawLoaderProgram.initial j) (builder p B beta d a).result =
      ((word p B beta d a j).val : ℤ) := by
  cases beta
  · exact RawLoaderProgram.alpha_correct p B d a (0 : Fin 1) (RawLoaderProgram.initial j) j rfl
  · exact RawLoaderProgram.beta_correct p B d a (0 : Fin 1) (RawLoaderProgram.initial j) j rfl

theorem builder_safe [NeZero q] {R : ℕ} (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    SafeTrace (loaderWidth p B R d a) (builder p B beta d a).code (RawLoaderProgram.initial j) := by
  cases beta
  · exact RawLoaderSafeTrace.alpha_safe p B hB d a (0 : Fin 1)
      (RawLoaderProgram.initial j) j rfl le_rfl
  · exact RawLoaderSafeTrace.beta_safe p B hB d a (0 : Fin 1)
      (RawLoaderProgram.initial j) j rfl le_rfl

theorem builder_steps (p B : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (builder p B beta d a).code.steps ≤
      600 * (m + 1) * (RawCoefficientCost.parameter p d) ^ 2 := by
  cases beta
  · exact (RawCoefficientCost.loader_polynomial_steps p B d a (0 : Fin 1)).1
  · exact (RawCoefficientCost.loader_polynomial_steps p B d a (0 : Fin 1)).2

def outputs (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    Fin (QuantumAngleEncoding.width p) →
      Fin (builder p B beta d a).out × Fin (loaderWidth p B R d a) :=
  fun j => ((builder p B beta d a).result,
    Fin.castLE (by unfold loaderWidth; omega) j)

abbrev lowered (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  RawWordNative.lowered (loaderWidth p B R d a) (builder p B beta d a).code

abbrev graph (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  compiled (lowered p B R beta d a).code

abbrev physicalBits (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) : ℕ :=
  1 * loaderWidth p B R d a + 3 * (graph p B R beta d a).aig.decls.size + QuantumAngleEncoding.width p

noncomputable def circuit (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  RawWordNative.native (builder p B beta d a).code (outputs p B R beta d a)

theorem compiled_value [NeZero q] {R : ℕ} (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R) :
    (lowered p B R beta d a).code.eval
      (fun i => SignedWord.encode (loaderWidth p B R d a) (RawLoaderProgram.initial j i))
      ((lowered p B R beta d a).registers (builder p B beta d a).result) =
      SignedWord.encode (loaderWidth p B R d a) ((word p B beta d a j).val : ℤ) := by
  rw [lowered, RawWordNative.source_output _ _ (builder_safe p B hB beta d a j),
    builder_correct p B beta d a j]

/-- Bound for the actual emitted compute/copy/uncompute circuit. -/
theorem circuit_event_bound (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (circuit p B R beta d a).eventCost.card ≤
      12 * (loaderWidth p B R d a + 1 +
        335400 * (loaderWidth p B R d a + 1) ^ 2 * (m + 1) *
          (RawCoefficientCost.parameter p d) ^ 2) + 2 * QuantumAngleEncoding.width p := by
  have h := RawWordNative.native_event_bound (builder p B beta d a).code (outputs p B R beta d a)
  have hs := builder_steps p B beta d a
  have hm := Nat.mul_le_mul_left (559 * (loaderWidth p B R d a + 1) ^ 2) hs
  unfold circuit
  nlinarith

theorem graph_size_bound (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (graph p B R beta d a).aig.decls.size ≤
      loaderWidth p B R d a + 1 +
        335400 * (loaderWidth p B R d a + 1) ^ 2 * (m + 1) *
          (RawCoefficientCost.parameter p d) ^ 2 := by
  have h := compiled_size (lowered p B R beta d a).code
  have hc := (lowered p B R beta d a).code.cost_bound
  have hl := lower_steps (w := loaderWidth p B R d a) (builder p B beta d a).code (fun i => i)
  have hs := builder_steps p B beta d a
  have hmul := Nat.mul_le_mul_left (43 * (loaderWidth p B R d a + 1) ^ 2) hl
  have hmul' := Nat.mul_le_mul_left (559 * (loaderWidth p B R d a + 1) ^ 2) hs
  change (graph p B R beta d a).aig.decls.size ≤ _ at h
  change (lowered p B R beta d a).code.steps ≤ _ at hl
  nlinarith

/-- All arithmetic work bits are explicitly allocated and bounded. -/
theorem physicalBits_bound (p B R : ℕ) (beta : Bool) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    physicalBits p B R beta d a ≤
      4 * loaderWidth p B R d a + 3 +
        1006200 * (loaderWidth p B R d a + 1) ^ 2 * (m + 1) *
          (RawCoefficientCost.parameter p d) ^ 2 + QuantumAngleEncoding.width p := by
  have h := graph_size_bound p B R beta d a
  unfold physicalBits
  nlinarith

/-- Full native execution from a frequency register.  Neither a coefficient,
angle approximation, oracle-correctness condition, nor SafeTrace is supplied.
The output is XORed into the angle register and every scratch bit is restored. -/
theorem circuit_refines [NeZero q] {R : ℕ} (p B : ℕ) (hB : 0 < B) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin R)
    (state : BooleanCompiler.State (physicalBits p B R beta d a))
    (hin : ∀i : Fin (1 * loaderWidth p B R d a), BooleanCompiler.read (inputWire (by
      unfold physicalBits; omega) i) state =
      assignment (fun i => SignedWord.encode (loaderWidth p B R d a) (RawLoaderProgram.initial j i)) i)
    (hclean : BooleanCompiler.CleanFrom (1 * loaderWidth p B R d a)
      (3 * (graph p B R beta d a).aig.decls.size) state) :
    ∃after : BooleanCompiler.State (physicalBits p B R beta d a),
      (circuit p B R beta d a).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i, i.val < 1 * loaderWidth p B R d a + 3 * (graph p B R beta d a).aig.decls.size →
        BooleanCompiler.read i after = BooleanCompiler.read i state) ∧
      (∀k : Fin (QuantumAngleEncoding.width p),
        let target := (refOutput (graph p B R beta d a).aig
          (WordArithmeticNative.refs (lowered p B R beta d a).code
            (RawWordNative.outputBits (builder p B beta d a).code (outputs p B R beta d a))) k).target
        BooleanCompiler.read target after =
          (BooleanCompiler.read target state ^^
            (SignedWord.encode (loaderWidth p B R d a) ((word p B beta d a j).val : ℤ)).getLsbD k.val)) := by
  obtain ⟨_, after, hc, hr, ho⟩ := RawWordNative.native_refines (builder p B beta d a).code
    (outputs p B R beta d a) (RawLoaderProgram.initial j)
    (builder_safe p B hB beta d a j) state hin hclean
  refine ⟨after, hc, hr, ?_⟩
  intro k
  simpa only [graph, lowered, outputs, Fin.val_castLE, builder_correct p B beta d a j] using ho k

end PESS.NativeLoaderExecution
