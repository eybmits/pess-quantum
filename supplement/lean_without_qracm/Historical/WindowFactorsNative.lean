import Historical.WindowFactors
import PESS.NativeLoaderExecution
import PESS.LoaderWidthBound

/-! Literal reversible circuit for both fixed-point components on a frequency
register. Its readout XORs the real and imaginary signed integers into two
output words. Arithmetic scratch and the supplied input are restored. -/
namespace PESS.PaperWindowFactorsNative
open scoped BigOperators
open RawNumeric RawProgram RawNumericProgram RawWordLowering NumericSafeTrace
open CoefficientProgramSafe CoefficientSafeTrace WordArithmeticProgram QuantumAlg AIGNative
open PaperWindowFactors
variable {m q : ℕ} [NeZero q]

def width (p : ℕ) (d : Fin m → ℕ) :=
  30000*(LoaderWidthBound.parameter (q:=q) (bits p) 1 q d+1)^6 + bits p + 3

instance widthNZ (p : ℕ) (d : Fin m → ℕ) : NeZero (width (q:=q) p d) :=
  ⟨by unfold width; omega⟩

abbrev build (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) := program p d a (0:Fin 1)

private theorem width_enough (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    normalizedWidth (bits p+(∏ i,d i).log2+1) d a ≤ width (q:=q) p d ∧
    coefficientBits (bits p) d a + bits p + 2 ≤ width (q:=q) p d := by
  have h := LoaderWidthBound.loaderWidth_polynomial (bits p) 1 q d a
  unfold RawLoaderSafeTrace.loaderWidth paddedWidth coefficientWidth amplitudeBits at h
  unfold width; omega

private theorem raw_bound (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    PairBound (coefficientBits p d a) (raw p d a k) :=
  pairBound_mono (pairBound_scale (integer_scalar_bound _) (normalized_bound _ d a _))
    (by unfold coefficientBits; omega)

/-- The native signed words decode to the actual integer numerators.
In particular no modular overflow qualifies as a correct numerical output. -/
theorem signed_numerators (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (k : ZMod q) :
    (SignedWord.encode (width (q:=q) p d) (digits p d a k).1).toInt = (digits p d a k).1 ∧
    (SignedWord.encode (width (q:=q) p d) (digits p d a k).2).toInt = (digits p d a k).2 := by
  have h := pairBound_rounded (bits p) (raw_bound (bits p) d a k)
  have w := (width_enough p d a).2
  exact ⟨SignedWord.decode_encode (NeZero.pos _) (fits_of_natAbs_le_pow w h.2.1),
    SignedWord.decode_encode (NeZero.pos _) (fits_of_natAbs_le_pow w h.2.2)⟩

theorem safe (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin q) :
    SafeTrace (width (q:=q) p d) (build p d a).code (RawLoaderProgram.initial j) := by
  let P := bits p
  let N := ∏ i,d i
  let i := (0:Fin 1)
  let v := RawLoaderProgram.initial j
  let mean := RawCoefficientProgram.normalized (P+N.log2+1) d a i
  let scaled := pairScaleConstant (Scalar.integer N) mean.result
  have hwidth := width_enough p d a
  have hn := normalized_safe (P+N.log2+1) d a i v j rfl j.isLt hwidth.1
  have hmean := RawCoefficientProgram.normalized_correct (P+N.log2+1) d a i v j rfl
  have hscaled := pairScaleConstant_correct (Scalar.integer N) mean.result (mean.code.eval v) _ hmean
  have hb := raw_bound P d a (j.val:ZMod q)
  have hr := pairRounded_safe (w:=width (q:=q) p d) P (coefficientBits P d a) scaled.result
    (scaled.code.eval (mean.code.eval v)) _ hscaled hb.1 hb.2.1 hb.2.2 hwidth.2
  simpa only [build,program,Build.append,safe_append] using
    And.intro hn (And.intro (ringOnly_safe (w:=width (q:=q) p d) scaled.code (by simp [scaled])
      (mean.code.eval v)) hr)

omit [NeZero q] in
theorem steps (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (build p d a).code.steps ≤ 500*(m+1)*(RawCoefficientCost.parameter (bits p) d)^2 := by
  let P := bits p
  let N := ∏ i,d i
  let i := (0:Fin 1)
  have h := RawCoefficientCost.factors_steps (P+N.log2+1+2*m+1) q i (List.ofFn fun i : Fin m => (d i,(a i).val))
  have hs : ((List.ofFn fun i : Fin m => (d i,(a i).val)).map
      (fun da => RawCoefficientCost.digitBound (P+N.log2+1+2*m+1) da.1 + 12)).sum ≤
      m * (400*(RawCoefficientCost.parameter P d)^2) := by
    rw [List.map_ofFn,List.sum_ofFn]
    calc _ ≤ ∑ _i:Fin m,400*(RawCoefficientCost.parameter P d)^2 :=
           Finset.sum_le_sum (fun j _ => RawCoefficientCost.digitBound_le P d j)
         _ = _ := by simp
  have hp : 1 ≤ (RawCoefficientCost.parameter P d)^2 := Nat.one_le_pow 2 _ (RawCoefficientCost.parameter_pos _ _)
  have five {n : ℕ} (x : PairRegs n) : (pairRounded P x).code.steps=5 := rfl
  simp only [build,program,Build.append,RawProgram.Program.steps_append,pairScaleConstant_steps]
  change (RawCoefficientProgram.normalized (P+N.log2+1) d a i).code.steps +
    (5+(pairRounded P _).code.steps) ≤ _
  rw [five]
  unfold RawCoefficientProgram.normalized
  change _ ≤ 500*(m+1)*(RawCoefficientCost.parameter P d)^2
  unfold RawCoefficientCost.factorsBound at h
  nlinarith

def outputs (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    Fin (width (q:=q) p d + width (q:=q) p d) → Fin (build p d a).out × Fin (width (q:=q) p d) :=
  Fin.addCases (fun k => ((build p d a).result.re,k)) (fun k => ((build p d a).result.im,k))

abbrev lowered (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  RawWordNative.lowered (width (q:=q) p d) (build p d a).code

abbrev graph (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) := compiled (lowered p d a).code

abbrev total (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  1*width (q:=q) p d + 3*(graph p d a).aig.decls.size + (width (q:=q) p d+width (q:=q) p d)

noncomputable def circuit (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :=
  RawWordNative.native (build p d a).code (outputs p d a)

/-- This list contains fixed-wire reversible instructions. It is the very
program denoting the circuit, rather than an auxiliary event estimate. -/
noncomputable def literals (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) : List (BooleanCompiler.Gate (total p d a)) :=
  AIGNative.code (graph p d a).aig (WordArithmeticNative.refs (lowered p d a).code
    (RawWordNative.outputBits (build p d a).code (outputs p d a)))

omit [NeZero q] in
theorem literal_execution (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    circuit p d a = BooleanCompiler.nativeProgram (literals p d a) := rfl

def readSigned (w : ℕ) (z : PaperWindowCompare.Pair) : Fin (w+w) → Bool :=
  Fin.addCases (fun i => (SignedWord.encode w z.1).getLsbD i.val)
    (fun i => (SignedWord.encode w z.2).getLsbD i.val)

def sizeBound (p : ℕ) (d : Fin m → ℕ) :=
  let w := width (q:=q) p d
  1*w + 1 + 559*(w+1)^2*(500*(m+1)*(RawCoefficientCost.parameter (bits p) d)^2)

omit [NeZero q] in
theorem resources (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (circuit p d a).eventCost.card ≤ 12*sizeBound (q:=q) p d + 4*width (q:=q) p d ∧
    total p d a ≤ 3*width (q:=q) p d + 3*sizeBound (q:=q) p d := by
  let w := width (q:=q) p d
  have st := steps p d a
  have hm := Nat.mul_le_mul_left (559*(w+1)^2) st
  have gate := RawWordNative.native_event_bound (build p d a).code (outputs p d a)
  have h := compiled_size (lowered p d a).code
  have hc := (lowered p d a).code.cost_bound
  have hl := lower_steps (w:=w) (build p d a).code (fun i => i)
  have hh := Nat.mul_le_mul_left (43*(w+1)^2) hl
  change (graph p d a).aig.decls.size ≤ _ at h
  change (lowered p d a).code.steps ≤ _ at hl
  change 43*(w+1)^2*(lowered p d a).code.steps ≤ _ at hh
  change (circuit p d a).eventCost.card ≤ 12*(1*w+1+559*(w+1)^2*(build p d a).code.steps)+2*(w+w) at gate
  change (circuit p d a).eventCost.card ≤ 12*(1*w+1+559*(w+1)^2*_)+4*w ∧
      1*w + 3*(graph p d a).aig.decls.size + (w+w) ≤ 3*w+3*(1*w+1+559*(w+1)^2*_)
  constructor <;> nlinarith

/-- Native compute-copy-uncompute for both components of the same complex
output. The register initialized with the frequency and every arithmetic
scratch bit are restored; the two output words may start arbitrarily. -/
theorem native_value (p : ℕ) (d : Fin m → ℕ) (a : Fin m → ZMod q) (j : Fin q)
    (state : BooleanCompiler.State (total p d a))
    (hin : ∀i : Fin (1*width (q:=q) p d),BooleanCompiler.read (inputWire (by unfold total; omega) i) state =
      assignment (fun s => SignedWord.encode (width (q:=q) p d) (RawLoaderProgram.initial j s)) i)
    (hclean : BooleanCompiler.CleanFrom (1*width (q:=q) p d) (3*(graph p d a).aig.decls.size) state) :
    ∃after : BooleanCompiler.State (total p d a),
      (circuit p d a).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i,i.val<1*width (q:=q) p d+3*(graph p d a).aig.decls.size →
        BooleanCompiler.read i after=BooleanCompiler.read i state) ∧
      (∀k : Fin (width (q:=q) p d+width (q:=q) p d),
        let target := (refOutput (graph p d a).aig (WordArithmeticNative.refs (lowered p d a).code
          (RawWordNative.outputBits (build p d a).code (outputs p d a))) k).target
        BooleanCompiler.read target after = (BooleanCompiler.read target state ^^
          readSigned (width (q:=q) p d) (digits p d a (j.val:ZMod q)) k)) := by
  obtain ⟨_,after,h,rest,readout⟩ := RawWordNative.native_refines (build p d a).code (outputs p d a)
    (RawLoaderProgram.initial j) (safe p d a j) state hin hclean
  refine ⟨after,h,rest,?_⟩
  have hv := program_correct p d a (0:Fin 1) (RawLoaderProgram.initial j) j rfl
  intro k
  apply (readout k).trans
  congr 1
  refine Fin.addCases ?_ ?_ k
  · intro t; simp only [outputs,readSigned,Fin.addCases_left,hv.1,build,digits]
  · intro t; simp only [outputs,readSigned,Fin.addCases_right,hv.2.1,build,digits]

omit [NeZero q] in
/-- For the paper's binary halves both parameters in the circuit bounds
reduce to linear expressions in the half length, precision and log modulus. -/
theorem binary_parameters (p : ℕ) :
    RawCoefficientCost.parameter (bits p) (fun _ : Fin m => 2) = p+15*m+102 ∧
    LoaderWidthBound.parameter (q:=q) (bits p) 1 q (fun _ : Fin m => 2) =
      p+15*m+2*q.log2+102 := by
  have h : GeometricEvaluation.rounds 2=2 := by
    rw [GeometricEvaluation.rounds_eq_log2_add_one (by decide)]; decide
  simp [RawCoefficientCost.parameter,RawCoefficientCost.roundsTotal,LoaderWidthBound.parameter,
    bits,h,Nat.log2_two_pow]; omega

end PESS.PaperWindowFactorsNative
