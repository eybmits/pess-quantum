module

public import PESS.WordArithmeticSSA

@[expose] public section

/-!
# Whole arithmetic programs compiled to native reversible gates

The same compiled graph whose semantics was verified supplies the actual
native gate list. Selected output bits are XORed into target bits, and every
input and graph work bit is restored. Gate counts concern this literal list.
-/

namespace PESS.WordArithmeticNative

open WordArithmeticProgram Std.Sat
open QuantumAlg
open AIGNative

variable {w n m r : ℕ} [NeZero w]

def refs (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    Fin r → AIG.Ref (compiled p).aig :=
  fun j => ((compiled p).refs (outputs j).1).get (outputs j).2.val (outputs j).2.isLt

noncomputable def native (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :=
  AIGNative.circuit (compiled p).aig (refs p outputs)

theorem native_event_bound (p : Program w n m) (outputs : Fin r → Fin m × Fin w) :
    (native p outputs).eventCost.card ≤
      12 * (n * w + 1 + 43 * (w + 1) ^ 2 * p.steps) + 2 * r := by
  have h := AIGNative.circuit_event_bound (compiled p).aig (refs p outputs)
  have hs := compiled_size p
  have hc := p.cost_bound
  unfold native
  omega

theorem output_denote (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (values : Fin n → BitVec w) (j : Fin r) :
    AIG.denote (assignment values) ⟨(compiled p).aig, refs p outputs j⟩ =
      (p.eval values (outputs j).1).getLsbD (outputs j).2.val :=
  compiled_correct p values (outputs j).1 (outputs j).2.val (outputs j).2.isLt

/-- Native execution, all requested arithmetic bits, and restoration of all
input and scratch bits are one theorem about one concrete circuit. -/
theorem native_refines (p : Program w n m) (outputs : Fin r → Fin m × Fin w)
    (values : Fin n → BitVec w)
    (x : BooleanCompiler.State (n * w + 3 * (compiled p).aig.decls.size + r))
    (hin : ∀i : Fin (n * w), BooleanCompiler.read (inputWire (by omega) i) x = assignment values i)
    (hclean : BooleanCompiler.CleanFrom (n * w) (3 * (compiled p).aig.decls.size) x) :
    (native p outputs).eventCost.card ≤
      12 * (n * w + 1 + 43 * (w + 1) ^ 2 * p.steps) + 2 * r ∧
    ∃y : BooleanCompiler.State (n * w + 3 * (compiled p).aig.decls.size + r),
      (native p outputs).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm x)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm y) ∧
      (∀i : Fin (n * w + 3 * (compiled p).aig.decls.size + r),
        i.val < n * w + 3 * (compiled p).aig.decls.size → BooleanCompiler.read i y = BooleanCompiler.read i x) ∧
      (∀j : Fin r, BooleanCompiler.read (refOutput (compiled p).aig (refs p outputs) j).target y =
        (BooleanCompiler.read (refOutput (compiled p).aig (refs p outputs) j).target x ^^
          (p.eval values (outputs j).1).getLsbD (outputs j).2.val)) := by
  obtain ⟨_, y, haction, hrestore, hout⟩ :=
    AIGNative.circuit_refines (compiled p).aig (refs p outputs) (assignment values) x hin hclean
  refine ⟨native_event_bound p outputs, y, haction, hrestore, ?_⟩
  intro j
  simpa only [output_denote] using hout j

end PESS.WordArithmeticNative
