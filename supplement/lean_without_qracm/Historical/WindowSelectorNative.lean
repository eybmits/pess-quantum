import Historical.WindowSelector

/-! Actual fixed-wire computation, copying and reversal of the selector.
An arbitrary list of output bits permits one circuit that returns all
amplitude words or a circuit that directly XORs the live half label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace PESS.PaperWindowSelectorNative
open PaperWindowSelector PaperWindowCompare
open RawWordLowering WordArithmeticProgram QuantumAlg AIGNative
open scoped BigOperators

inductive Field | side | realPart | imagPart | denominator | toggle

def reg : Field → Fin 35
  | .side => 18 | .realPart => 30 | .imagPart => 31 | .denominator => 33 | .toggle => 34

def get (k : ℕ) (l r : Pair) (f : Bool) (z : RawNumeric.Pair) : Field → ℤ
  | .side => bit (pick k l r) | .realPart => z.re | .imagPart => z.im
  | .denominator => z.denominator | .toggle => bit (f && pick k l r)

variable {o : ℕ}
def outputs {b : ℕ} (out : Fin o → Field × Fin (wordWidth b)) (i : Fin o) := (reg (out i).1,(out i).2)

def ampOutputs (b : ℕ) : Fin (wordWidth b+(wordWidth b+wordWidth b)) → Field × Fin (wordWidth b) :=
  Fin.addCases (fun i => (.realPart,i)) (Fin.addCases (fun i => (.imagPart,i)) (fun i => (.denominator,i)))

def resetOutput (b : ℕ) (_ : Fin 1) : Field × Fin (wordWidth b) := (.toggle,0)

abbrev lowered (b bits : ℕ) (dc : ℤ) (den scale : ℕ) :=
  RawWordNative.lowered (wordWidth b) (code bits dc den scale)
abbrev graph (b bits : ℕ) (dc : ℤ) (den scale : ℕ) := compiled (lowered b bits dc den scale).code
abbrev total (b bits : ℕ) (dc : ℤ) (den scale cnt : ℕ) :=
  7*wordWidth b+3*(graph b bits dc den scale).aig.decls.size+cnt
noncomputable def circuit (b bits : ℕ) (dc : ℤ) (den scale : ℕ) (out : Fin o → Field × Fin (wordWidth b)) :=
  RawWordNative.native (code bits dc den scale) (outputs out)
noncomputable def physicalTarget (b bits : ℕ) (dc : ℤ) (den scale : ℕ) (out : Fin o → Field × Fin (wordWidth b))
    (i : Fin o) : Fin (total b bits dc den scale o) :=
  (refOutput (graph b bits dc den scale).aig (WordArithmeticNative.refs (lowered b bits dc den scale).code
    (RawWordNative.outputBits (code bits dc den scale) (outputs out))) i).target

def graphBound (b : ℕ) := 7*wordWidth b+1+559*(wordWidth b+1)^2*28

theorem resources (b bits : ℕ) (dc : ℤ) (den scale : ℕ) (out : Fin o → Field × Fin (wordWidth b)) :
    (circuit b bits dc den scale out).eventCost.card ≤ 12*graphBound b+2*o ∧
    total b bits dc den scale o ≤ 7*wordWidth b+3*graphBound b+o := by
  let p := code bits dc den scale
  have hp : p.steps=28 := rfl
  have gate := RawWordNative.native_event_bound p (outputs out)
  have h := compiled_size (lowered b bits dc den scale).code
  have hc := (lowered b bits dc den scale).code.cost_bound
  have hl := lower_steps (w:=wordWidth b) p (fun i => i)
  rw [hp] at gate hl
  change (lowered b bits dc den scale).code.steps ≤ 13*28 at hl
  change (graph b bits dc den scale).aig.decls.size ≤ _ at h
  refine ⟨gate,?_⟩
  have hm := Nat.mul_le_mul_left (43*(wordWidth b+1)^2) hl
  unfold total graphBound; nlinarith

theorem native_output (b bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (half flag : Bool) (hk : k≤2^b) (hl : FitsPair b l) (hr : FitsPair b r)
    (out : Fin o → Field × Fin (wordWidth b)) (state : BooleanCompiler.State (total b bits dc den scale o))
    (hin : ∀i : Fin (7*wordWidth b),BooleanCompiler.read (inputWire (by unfold total;omega) i) state =
      assignment (fun x => SignedWord.encode (wordWidth b) (input k l r half flag x)) i)
    (hclean : BooleanCompiler.CleanFrom (7*wordWidth b) (3*(graph b bits dc den scale).aig.decls.size) state) :
    ∃after : BooleanCompiler.State (total b bits dc den scale o),
      (circuit b bits dc den scale out).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i,i.val<7*wordWidth b+3*(graph b bits dc den scale).aig.decls.size →
        BooleanCompiler.read i after=BooleanCompiler.read i state) ∧
      (∀i,BooleanCompiler.read (physicalTarget b bits dc den scale out i) after =
        (BooleanCompiler.read (physicalTarget b bits dc den scale out i) state ^^
          (SignedWord.encode (wordWidth b) (get k l r flag (number bits k dc den scale hd hs l r half)
            (out i).1)).getLsbD (out i).2.val)) := by
  obtain ⟨_,after,h,rest,rd⟩ := RawWordNative.native_refines (code bits dc den scale) (outputs out)
    (input k l r half flag) (safe b bits k dc den scale l r half flag hk hl hr) state hin hclean
  refine ⟨after,h,rest,?_⟩
  intro i
  apply (rd i).trans
  obtain ⟨h1,h2,h3,h4,h5⟩ := eval bits k dc den scale hd hs l r half flag
  have hf (y : Field) : (code bits dc den scale).eval (input k l r half flag) (reg y) =
      get k l r flag (number bits k dc den scale hd hs l r half) y := by
    cases y with
    | side => exact h1
    | realPart => exact h2
    | imagPart => exact h3
    | denominator => exact h4
    | toggle => exact h5
  exact congrArg (fun t : ℤ => BooleanCompiler.read (physicalTarget b bits dc den scale out i) state ^^
    (SignedWord.encode (wordWidth b) t).getLsbD (out i).2.val) (hf (out i).1)

/-- The one-output circuit targets the existing half-label wire. Its old
basis value is arbitrary. This equals the paper's flagged branch reset. -/
theorem native_reset (b bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (half flag : Bool) (hk : k≤2^b) (hl : FitsPair b l) (hr : FitsPair b r)
    (state : BooleanCompiler.State (total b bits dc den scale 1))
    (hin : ∀i : Fin (7*wordWidth b),BooleanCompiler.read (inputWire (by unfold total;omega) i) state =
      assignment (fun x => SignedWord.encode (wordWidth b) (input k l r half flag x)) i)
    (hclean : BooleanCompiler.CleanFrom (7*wordWidth b) (3*(graph b bits dc den scale).aig.decls.size) state) :
    ∃after, (circuit b bits dc den scale (resetOutput b)).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i,i.val<7*wordWidth b+3*(graph b bits dc den scale).aig.decls.size →
        BooleanCompiler.read i after=BooleanCompiler.read i state) ∧
      (let w := physicalTarget b bits dc den scale (resetOutput b) 0
       BooleanCompiler.read w after = (BooleanCompiler.read w state ^^ (flag && pick k l r))) := by
  obtain ⟨after,h,rest,rd⟩ := native_output b bits k dc den scale hd hs l r half flag hk hl hr
    (resetOutput b) state hin hclean
  refine ⟨after,h,rest,(rd 0).trans ?_⟩
  cases e : flag && pick k l r <;>
    simp [get,resetOutput,e,bit,SignedWord.encode,wordWidth]

end PESS.PaperWindowSelectorNative
