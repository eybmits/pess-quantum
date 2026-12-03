import Historical.WindowSelectorRotation

/-! A single integer SSA combines factor selection, rational normalization,
range clipping and either of the numerical rotation-angle computations.
The emitted reversible gates run on all scales, including incorrect guesses.
At an admissible scale the checked clipping map is inactive. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace PESS.PaperWindowSelectorAngles
open PaperWindowSelector PaperWindowSelectorInputs PaperWindowCompare
open RawProgram RawNumericProgram RawWordLowering NumericSafeTrace QuantumAlg AIGNative WordArithmeticProgram

def registers : PairRegs 35 := ⟨30,31,33⟩
def clipper := RawCoefficientProgram.clip registers

def build (bits : ℕ) (dc : ℤ) (den scale angle : ℕ) (axis : Bool) : Build 7 Fin :=
  let rest := clipper.append (NativeNumericExecution.builder angle axis clipper.result)
  ⟨rest.out,(code bits dc den scale).append rest.code,rest.result⟩

def operand (b angle : ℕ) := angleWidth angle (2*b) + 2*b + 7
def width (b angle : ℕ) := wordWidth (operand b angle)
instance (b angle : ℕ) : NeZero (width b angle) := ⟨by unfold width wordWidth;omega⟩

theorem dyadic_angle (angle : ℕ) (axis : Bool) (z : RawNumeric.Pair) :
    ((NativeNumericExecution.integerAngle angle axis z:ℤ):ℚ)/(2:ℚ)^angle =
    if axis then QuantumNumericLoader.betaDyadic angle z.value else QuantumNumericLoader.alphaDyadic angle z.value := by
  cases axis <;> simp [NativeNumericExecution.integerAngle,RawNumericAngles.alphaRounded_value,
    RawNumericAngles.betaRounded_value,QuantumNumericLoader.alphaDyadic,QuantumNumericLoader.betaDyadic,
    RationalComplex.round]

theorem contract (b bits k : ℕ) (dc : ℤ) (den scale angle : ℕ) (axis : Bool) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (side flag : Bool) (hk : k≤2^b) (hl : FitsPair b l) (hr : FitsPair b r)
    (hc : dc.natAbs≤2^b) (hden : den≤2^b) (hscale : scale≤2^b) (hbits : bits≤b) :
    let v := input k l r side flag
    let z := number bits k dc den scale hd hs l r side
    let op := build bits dc den scale angle axis
    SafeTrace (width b angle) op.code v ∧
      op.code.eval v op.result = NativeNumericExecution.integerAngle angle axis (RawNumericCoefficient.clip z) := by
  intro v z op
  let w := width b angle
  let select := code bits dc den scale
  let values := select.eval v
  let values' := clipper.code.eval values
  have he := eval bits k dc den scale hd hs l r side flag
  have rep : registers.Represents values z := ⟨he.2.1,he.2.2.1,he.2.2.2.1⟩
  have hpair := selected_bound b bits k dc den scale hd hs l r side hl hr hc hden hscale hbits
  have hclip := RawCoefficientProgram.clip_correct registers values z rep
  have hsize : PairBound (2*b) (RawNumericCoefficient.clip z) := by
    unfold RawNumericCoefficient.clip;split
    · exact hpair
    · simpa [PairBound,RawNumeric.Pair.zero] using (Nat.one_le_pow (2*b) 2 (by decide))
  have hnorm : NumericClipping.normSquare (RawNumericCoefficient.clip z).value ≤ 4/9 := by
    rw [RawNumericCoefficient.clip_value]
    unfold NumericClipping.clip;split
    · assumption
    · norm_num [NumericClipping.normSquare,RationalComplex.zero]
  have widen : (2:ℕ)^b ≤ 2^(operand b angle) := Nat.pow_le_pow_right (by decide) (by unfold operand;omega)
  have hsel := safe (operand b angle) bits k dc den scale l r side flag (hk.trans widen)
    ⟨hl.1.trans widen,hl.2.trans widen⟩ ⟨hr.1.trans widen,hr.2.trans widen⟩
  have cs := CoefficientProgramSafe.clip_safe (w:=w) (2*b) registers values z rep hpair
    (by unfold w width wordWidth operand;omega)
  have high : angleWidth angle (2*b)≤w := by unfold w width wordWidth operand;omega
  have angles : SafeTrace w (NativeNumericExecution.builder angle axis clipper.result).code values' := by
    cases axis
    · exact alphaRounded_safe angle (2*b) clipper.result values' _ hclip hsize hnorm high
    · exact betaRounded_safe angle (2*b) clipper.result values' _ hclip hsize hnorm high
  constructor
  · change SafeTrace w (select.append (clipper.code.append (NativeNumericExecution.builder angle axis clipper.result).code)) v
    rw [safe_append,safe_append]
    exact ⟨hsel,cs,angles⟩
  · simpa only [op,build,Build.append,RawProgram.Program.eval_append] using
      NativeNumericExecution.builder_correct angle axis clipper.result values' _ hclip

theorem scratch_width_poly (b angle : ℕ) :
    width b angle ≤ 2*(20*(angle+2*b+1)^5+2*b+7)+5 := by
  have h := LoaderWidthBound.angleWidth_bound angle (2*b) (angle+2*b+1) (by omega) (by omega) (by omega)
  unfold width wordWidth operand;omega

theorem steps (bits : ℕ) (dc : ℤ) (den scale angle : ℕ) (axis : Bool) :
    (build bits dc den scale angle axis).code.steps ≤ 70+2*angle^2+32*angle := by
  have h := NativeNumericExecution.builder_steps angle axis clipper.result
  have first : (code bits dc den scale).steps=28 := rfl
  have second : clipper.code.steps=15 := rfl
  rw [build]; simp only [Build.append,RawProgram.Program.steps_append,first,second];omega

namespace Physical
variable {w : ℕ} [NeZero w]
def output (p : Build 7 Fin) (j : Fin w) := (p.result,j)
abbrev lower (p : Build 7 Fin) (w : ℕ) := RawWordNative.lowered w p.code
abbrev graph (p : Build 7 Fin) (w : ℕ) [NeZero w] := compiled (lower p w).code
abbrev space (p : Build 7 Fin) (w : ℕ) [NeZero w] := 7*w + 3*(graph p w).aig.decls.size + w

noncomputable def run (p : Build 7 Fin) (w : ℕ) [NeZero w] :
    UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical (space p w)).toQuantum :=
  RawWordNative.native p.code (output (w:=w) p)

def graphBound (w s : ℕ) := 7*w+1+559*(w+1)^2*s

theorem resource_bounds (p : Build 7 Fin) (s : ℕ) (hs : p.code.steps≤s) :
    (run p w).eventCost.card ≤ 12*graphBound w s+2*w ∧ space p w ≤ 8*w+3*graphBound w s := by
  have gate := RawWordNative.native_event_bound p.code (output (w:=w) p)
  have h := compiled_size (lower p w).code
  change (graph p w).aig.decls.size ≤ _ at h
  have hc := (lower p w).code.cost_bound
  have hl := lower_steps (w:=w) p.code (fun i => i)
  change (lower p w).code.steps ≤ 13*p.code.steps at hl
  have hm := Nat.mul_le_mul_left (43*(w+1)^2) hl
  have hm' := Nat.mul_le_mul_left (559*(w+1)^2) hs
  change (run p w).eventCost.card ≤ _ at gate
  unfold graphBound space
  constructor <;> nlinarith

/-- The actual native frequency-side arithmetic returns all output bits and
restores every input and arithmetic work wire. -/
def Returns (w : ℕ) [NeZero w] (p : Build 7 Fin) (v : Fin 7 → ℤ) (val : ℤ) : Prop :=
  ∀ (state : BooleanCompiler.State (space p w)),
    (∀i : Fin (7*w), BooleanCompiler.read (inputWire (by unfold space; omega) i) state =
      assignment (fun x => SignedWord.encode w (v x)) i) →
    BooleanCompiler.CleanFrom (7*w) (3*(graph p w).aig.decls.size) state →
    ∃ after : BooleanCompiler.State (space p w),
      (run p w).applyNormalized OracleModel.emptyInterpretation
        (NormalizedVector.ket ((QubitLayout.canonical (space p w)).basisEquiv.symm state)) =
        NormalizedVector.ket ((QubitLayout.canonical (space p w)).basisEquiv.symm after) ∧
      (∀i,i.val<7*w+3*(graph p w).aig.decls.size → BooleanCompiler.read i after=BooleanCompiler.read i state) ∧
      (∀j : Fin w,let target := (refOutput (graph p w).aig (WordArithmeticNative.refs (lower p w).code
            (RawWordNative.outputBits p.code (output (w:=w) p))) j).target
       BooleanCompiler.read target after = (BooleanCompiler.read target state ^^
         (SignedWord.encode w val).getLsbD j.val))

theorem returns (p : Build 7 Fin) (v : Fin 7 → ℤ) (val : ℤ) (sf : SafeTrace w p.code v)
    (ev : p.code.eval v p.result=val) : Returns w p v val := by
  intro st h clean
  obtain ⟨_,aft,ap,rest,read⟩ := RawWordNative.native_refines p.code (output (w:=w) p) v sf st h clean
  exact ⟨aft,ap,rest,fun j => by simpa only [output,ev] using read j⟩
end Physical

theorem resources (b bits : ℕ) (dc : ℤ) (den scale angle : ℕ) (axis : Bool) :
    let p := build bits dc den scale angle axis
    let w := width b angle
    let T := Physical.graphBound w (70+2*angle^2+32*angle)
    (Physical.run p w).eventCost.card≤12*T+2*w ∧ Physical.space p w≤8*w+3*T :=
  Physical.resource_bounds _ _ (steps bits dc den scale angle axis)

/-- The same native circuit computes the checked amplitude, clips it on
incorrect guesses, and emits the signed numerator of the selected angle. -/
theorem native_angle (b bits k : ℕ) (dc : ℤ) (den scale angle : ℕ) (axis : Bool) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (side flag : Bool) (hk : k≤2^b) (hl : FitsPair b l) (hr : FitsPair b r)
    (hc : dc.natAbs≤2^b) (hden : den≤2^b) (hscale : scale≤2^b) (hbits : bits≤b) :
    Physical.Returns (width b angle) (build bits dc den scale angle axis) (input k l r side flag)
      (NativeNumericExecution.integerAngle angle axis (RawNumericCoefficient.clip (number bits k dc den scale hd hs l r side))) := by
  obtain ⟨sf,ev⟩ := contract b bits k dc den scale angle axis hd hs l r side flag hk hl hr hc hden hscale hbits
  exact Physical.returns _ _ _ sf ev

/-- A logarithmic grid of exactly normalizable budgets covers every
positive excess up to the population ceiling, with factor four slack. -/
theorem square_guesses (F ell : ℕ) (hF : 0<F) (ceil : F≤2^ell) :
    ∃i≤ell,F≤2*((2:ℕ)^i)^2 ∧ 2*((2:ℕ)^i)^2≤4*F := by
  let B := fun i : ℕ => 2*((2:ℕ)^i)^2
  have up : F≤B ell := by
    have h : 1≤(2:ℕ)^ell := Nat.one_le_pow _ _ (by decide)
    unfold B; nlinarith
  have e : ∃i,F≤B i := ⟨ell,up⟩
  let i := Nat.find e
  refine ⟨i,Nat.find_min' e up,Nat.find_spec e,?_⟩
  cases h : i with
  | zero => simp;omega
  | succ t =>
    have prev : B t < F := Nat.lt_of_not_ge (Nat.find_min e (show t < i from by omega))
    change 2*(2^t)^2<F at prev
    rw [pow_succ (2:ℕ) t];nlinarith

open QuantumAngleCircuit QuantumAmplification QuantumRotationExecution
/-! A two's-complement rotation word uses the unsigned bit rotations
and an extra sign-controlled correction on the most significant wire. -/
noncomputable def drive (w p : ℕ) (hw : 0<w) (axis : Bool) : List (Gate w) :=
  unsignedCode w p axis ++ controlledCode axis ⟨w-1,by omega⟩ (-((2:ℝ)^w)/((2:ℝ)^p))

theorem drive_length (w p : ℕ) (hw : 0<w) (axis : Bool) :
    (drive w p hw axis).length=8*w+8 := by
  simp [drive,unsignedCode_length,controlledCode_length]

theorem drive_executes (w p : ℕ) (hw : 0<w) (axis : Bool) (v : State (Word w × Bool)) :
    execute (drive w p hw axis) v = controlled axis
      (fun x => ((BitVec.ofFin x).toInt:ℝ)/(2:ℝ)^p) v := by
  rw [drive,execute_append,unsignedCode_executes,controlledCode_executes,controlled_add]
  congr 1; funext x
  have flag : (BitVec.ofFin x).msb = x.val.testBit (w-1) := by
    rw [BitVec.msb_eq_getLsbD_last];rfl
  rw [BitVec.toInt_eq_msb_cond,flag]
  cases x.val.testBit (w-1) <;> simp ; ring

theorem angle_fits (p : ℕ) (width : ℕ) (hw : p+5≤width) (axis : Bool) (z : RawNumeric.Pair)
    (hn : NumericClipping.normSquare z.value ≤ 4/9) :
    (SignedWord.encode width (NativeNumericExecution.integerAngle p axis z)).toInt =
      NativeNumericExecution.integerAngle p axis z := by
  let t := NativeNumericExecution.integerAngle p axis z
  have hangle := QuantumAngleEncoding.dyadic_angle_bounds p z.value hn
  have r : |(t:ℝ)/(2:ℝ)^p|≤8 := by
    have numeric : (((t:ℤ):ℚ)/(2:ℚ)^p:ℚ) =
        if axis then QuantumNumericLoader.betaDyadic p z.value else QuantumNumericLoader.alphaDyadic p z.value := by
      cases axis <;> simp [t,NativeNumericExecution.integerAngle,RawNumericAngles.alphaRounded_value,
        RawNumericAngles.betaRounded_value,QuantumNumericLoader.alphaDyadic,QuantumNumericLoader.betaDyadic,
        RationalComplex.round]
    have e := congrArg (fun u : ℚ => (u:ℝ)) numeric
    cases axis <;> push_cast at e <;> simpa only [ite_true,Bool.false_eq_true,ite_false,e] using
      (by first | exact hangle.1 | exact hangle.2)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^p)] at r
  have hb : |(t:ℝ)| ≤ (2:ℝ)^(p+3) := by
    rw [pow_add];norm_num;linarith [(div_le_iff₀ (by positivity : (0:ℝ)<2^p)).mp r]
  apply SignedWord.decode_encode (by omega)
  apply NumericSafeTrace.fits_of_abs_le_pow (b:=p+3) (by omega)
  exact_mod_cast hb


/-- The signed-word driver interprets the word actually emitted by the
angle evaluator as precisely the certified dyadic angle. -/
theorem emitted_angle (b p : ℕ) (axis : Bool) (z : RawNumeric.Pair)
    (hc : NumericClipping.normSquare z.value ≤ 4/9) :
    (((SignedWord.encode (width b p) (NativeNumericExecution.integerAngle p axis z)).toInt:ℤ):ℝ)/(2:ℝ)^p =
      if axis then (QuantumNumericLoader.betaDyadic p z.value:ℝ) else (QuantumNumericLoader.alphaDyadic p z.value:ℝ) := by
  have hw : p+5≤width b p := by unfold width wordWidth operand NumericSafeTrace.angleWidth;omega
  rw [angle_fits p (width b p) hw axis z hc]
  have e := congrArg (fun u : ℚ => (u:ℝ)) (dyadic_angle p axis z)
  cases axis <;> simpa only [ite_true,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_intCast] using e

end PESS.PaperWindowSelectorAngles
