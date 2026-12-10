import Analysis.FiniteAbelianLoaderWidth
import Analysis.FiniteAbelianRankedSource
import PESS.NativeLoaderExecution

/-! A compiled angle oracle for the finite-product sampler. One binary
frequency rank is its only input. Both output words are those used by the
rounded source on the initialized rank register. -/
namespace PESS.FiniteAbelianNativeAngles
open scoped BigOperators
open RawProgram RawNumeric RawNumericProgram RawWordLowering NumericSafeTrace QuantumAngleEncoding
open FiniteAbelianDigitProgram FiniteAbelianCoefficients FiniteAbelianLoaderProgram
open QuantumAlg AIGNative
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

theorem entry_value (p B : ℕ) (j : Fin (QuantumPaddedExecution.sourceDimension (FiniteAbelianRankedSource.order q))) :
    (entryValue q d a p B j.val).value = FiniteAbelianRankedSource.entry q d a p B (j,true) := by
  by_cases h : j.val<∏ i,q i
  · simp only [entryValue,List.prod_ofFn,RawNumericCoefficient.clip_value,Pair.value_scale,
      Scalar.value_constant,FiniteAbelianRankedSource.entry,FiniteAbelianRankedSource.read,
      FiniteAbelianRankedSource.order,h,dite_eq_left,ite_true,FiniteAbelianNumericSource.raw]
    rw [raw_value q d a p (⟨j.val,h⟩ : Fin (∏ i,q i))]
    simp [Rat.mkRat_eq_div]
  · simp [entryValue,List.prod_ofFn,h,FiniteAbelianRankedSource.entry,FiniteAbelianRankedSource.read,
      FiniteAbelianRankedSource.order,Pair.value_zero]

theorem norm_bound (p B j : ℕ) :
    NumericClipping.normSquare (entryValue q d a p B j).value ≤ 4/9 := by
  unfold entryValue
  split
  · rw [RawNumericCoefficient.clip_value]
    unfold NumericClipping.clip
    split
    · assumption
    · norm_num [NumericClipping.normSquare,RationalComplex.zero]
  · rw [Pair.value_zero]
    norm_num [NumericClipping.normSquare,RationalComplex.zero]

def loaderWidth (p B R : ℕ) := FiniteAbelianLoaderWidth.width q d a p B R +
  angleWidth p (FiniteAbelianLoaderWidth.scaledBits q d a p B) + QuantumAngleEncoding.width p + 1

instance widthNeZero (p B R : ℕ) : NeZero (loaderWidth q d a p B R) := ⟨by unfold loaderWidth; omega⟩

def builder (p B : ℕ) (beta : Bool) : Build 1 Fin :=
  let s := entry q d a p B (0 : Fin 1)
  let t := match beta with | true => RawAngleProgram.betaRounded p s.result | false => RawAngleProgram.alphaRounded p s.result
  s.append (t.append (RawLoaderProgram.offsetProgram p t.result))

def word (p B : ℕ) (beta : Bool) (j : ℕ) : QuantumAngleCircuit.Word (QuantumAngleEncoding.width p) :=
  match beta with
  | true => betaWord p (entryValue q d a p B j).value
  | false => alphaWord p (entryValue q d a p B j).value

theorem builder_correct {R : ℕ} (p B : ℕ) (beta : Bool) (j : Fin R) :
    (builder q d a p B beta).code.eval (RawLoaderProgram.initial j) (builder q d a p B beta).result =
      ((word q d a p B beta j.val).val : ℤ) := by
  let s := entry q d a p B (0 : Fin 1)
  let v := RawLoaderProgram.initial j
  have hs := entry_correct q d a p B (0 : Fin 1) v j.val rfl
  have hn := norm_bound q d a p B j.val
  cases beta
  · let t := RawAngleProgram.alphaRounded p s.result
    have h := RawAngleProgram.alphaRounded_correct p s.result (s.code.eval v) _ hs
    have ho := RawLoaderProgram.offsetProgram_correct p t.result (t.code.eval (s.code.eval v))
    rw [h,RawNumericAngles.alphaRounded_value] at ho
    have he := RawLoaderProgram.encoded_integer p (NumericAngles.alphaApprox p _) ((dyadic_angle_bounds p _ hn).1)
    simpa only [builder,word,Build.append,Program.eval_append,alphaWord,s,t,v] using ho.trans he
  · let t := RawAngleProgram.betaRounded p s.result
    have h := RawAngleProgram.betaRounded_correct p s.result (s.code.eval v) _ hs
    have ho := RawLoaderProgram.offsetProgram_correct p t.result (t.code.eval (s.code.eval v))
    rw [h,RawNumericAngles.betaRounded_value] at ho
    have he := RawLoaderProgram.encoded_integer p (NumericAngles.betaApprox p _) ((dyadic_angle_bounds p _ hn).2)
    simpa only [builder,word,Build.append,Program.eval_append,betaWord,s,t,v] using ho.trans he

attribute [local irreducible] RingOnly SafeTrace

theorem builder_safe {R : ℕ} (p B : ℕ) (beta : Bool) (j : Fin R) :
    SafeTrace (loaderWidth q d a p B R) (builder q d a p B beta).code (RawLoaderProgram.initial j) := by
  let s := entry q d a p B (0 : Fin 1)
  let v := RawLoaderProgram.initial j
  let w := loaderWidth q d a p B R
  let b := FiniteAbelianLoaderWidth.scaledBits q d a p B
  have hs := FiniteAbelianLoaderWidth.entry_safe q d a p B R w (0 : Fin 1) v j.val rfl j.isLt
    (by unfold w loaderWidth; omega)
  have hc := entry_correct q d a p B (0 : Fin 1) v j.val rfl
  have hb := FiniteAbelianLoaderWidth.entry_bound q d a p B j.val
  have hn := norm_bound q d a p B j.val
  have hw : angleWidth p b ≤ w := by unfold w b loaderWidth; omega
  cases beta
  · simp only [builder,Build.append,safe_append]
    exact ⟨hs,alphaRounded_safe p b s.result (s.code.eval v) _ hc hb hn hw,ringOnly_safe _ (RawLoaderSafeTrace.offset_ringOnly ..) _⟩
  · simp only [builder,Build.append,safe_append]
    exact ⟨hs,betaRounded_safe p b s.result (s.code.eval v) _ hc hb hn hw,ringOnly_safe _ (RawLoaderSafeTrace.offset_ringOnly ..) _⟩

def work (p : ℕ) := 4*k+FiniteAbelianCompiledCoefficient.work (k:=k) d p+2*p^2+32*p+100

theorem builder_steps (p B : ℕ) (beta : Bool) :
    (builder q d a p B beta).code.steps ≤ work (k:=k) d p := by
  let ds := collect q (List.finRange k) (0 : Fin 1) (fun _ => 0)
  have h := FiniteAbelianCompiledCoefficient.program_steps q d a p false ds.result
  dsimp only [ds] at h
  cases beta <;> simp only [builder,entry,FiniteAbelianLoaderProgram.coefficient,insertDC,Build.append,
    Program.steps_append,collect_steps,List.length_finRange,RawNumericProgram.pairScaleConstant_steps,
    RawCoefficientProgram.zeroTest,RawCoefficientProgram.selectPair,RawCoefficientProgram.clip,
    RawCoefficientProgram.outside,RawCoefficientProgram.inside,pairConstant,RawLoaderProgram.offsetProgram,RawAngleProgram.alphaRounded_steps,
    RawAngleProgram.betaRounded_steps,Program.steps,work] <;> omega
open WordArithmeticProgram

def outputs (p B R : ℕ) (beta : Bool) :
    Fin (QuantumAngleEncoding.width p) →
      Fin (builder q d a p B beta).out × Fin (loaderWidth q d a p B R) :=
  fun j => ((builder q d a p B beta).result,
    Fin.castLE (by unfold loaderWidth; omega) j)

abbrev lowered (p B R : ℕ) (beta : Bool) :=
  RawWordNative.lowered (loaderWidth q d a p B R) (builder q d a p B beta).code

abbrev graph (p B R : ℕ) (beta : Bool) :=
  compiled (lowered q d a p B R beta).code

abbrev physicalBits (p B R : ℕ) (beta : Bool) : ℕ :=
  1 * loaderWidth q d a p B R + 3 * (graph q d a p B R beta).aig.decls.size + QuantumAngleEncoding.width p

noncomputable def circuit (p B R : ℕ) (beta : Bool) :=
  RawWordNative.native (builder q d a p B beta).code (outputs q d a p B R beta)

/-- The native circuit preserves its input and work bits and XORs the output angle into its target. -/
theorem circuit_refines {R : ℕ} (p B : ℕ) (beta : Bool)
    (j : Fin R)
    (state : BooleanCompiler.State (physicalBits q d a p B R beta))
    (hin : ∀i : Fin (1 * loaderWidth q d a p B R), BooleanCompiler.read (inputWire (by
      unfold physicalBits; omega) i) state =
      assignment (fun i => SignedWord.encode (loaderWidth q d a p B R) (RawLoaderProgram.initial j i)) i)
    (hclean : BooleanCompiler.CleanFrom (1 * loaderWidth q d a p B R)
      (3 * (graph q d a p B R beta).aig.decls.size) state) :
    ∃after : BooleanCompiler.State (physicalBits q d a p B R beta),
      (circuit q d a p B R beta).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm after) ∧
      (∀i, i.val < 1 * loaderWidth q d a p B R + 3 * (graph q d a p B R beta).aig.decls.size →
        BooleanCompiler.read i after = BooleanCompiler.read i state) ∧
      (∀k : Fin (QuantumAngleEncoding.width p),
        let target := (refOutput (graph q d a p B R beta).aig
          (WordArithmeticNative.refs (lowered q d a p B R beta).code
            (RawWordNative.outputBits (builder q d a p B beta).code (outputs q d a p B R beta))) k).target
        BooleanCompiler.read target after =
          (BooleanCompiler.read target state ^^
            (SignedWord.encode (loaderWidth q d a p B R) ((word q d a p B beta j.val).val : ℤ)).getLsbD k.val)) := by
  obtain ⟨_, after, hc, hr, ho⟩ := RawWordNative.native_refines (builder q d a p B beta).code
    (outputs q d a p B R beta) (RawLoaderProgram.initial j)
    (builder_safe q d a p B beta j) state hin hclean
  refine ⟨after, hc, hr, ?_⟩
  intro k
  simpa only [graph, lowered, outputs, Fin.val_castLE, builder_correct q d a p B beta j] using ho k


theorem circuit_event_bound (p B R : ℕ) (beta : Bool) :
    (circuit q d a p B R beta).eventCost.card ≤
      12*(loaderWidth q d a p B R+1+559*(loaderWidth q d a p B R+1)^2*work (k:=k) d p)
        +2*QuantumAngleEncoding.width p := by
  have h := RawWordNative.native_event_bound (builder q d a p B beta).code (outputs q d a p B R beta)
  have hs := Nat.mul_le_mul_left (559*(loaderWidth q d a p B R+1)^2) (builder_steps q d a p B beta)
  unfold circuit
  nlinarith

end
end PESS.FiniteAbelianNativeAngles
