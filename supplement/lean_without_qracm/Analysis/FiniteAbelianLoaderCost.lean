import Analysis.FiniteAbelianResourceSize

/-! Gate and qubit bounds for the actual emitted finite-product coefficient
circuits, polynomial in the explicit list input length for every allowed guess. -/
namespace PESS.FiniteAbelianLoaderCost
open scoped BigOperators
open FiniteAbelianResourceSize FiniteAbelianArithmetic FiniteAbelianLoaderWidth FiniteAbelianNativeAngles
open FiniteAbelianCoefficients FiniteAbelianRankedSource QuantumPaddedExecution CoreResourceExecution
open WordArithmeticProgram RawWordLowering

noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def entryBits (L : ℕ) := coefficientWidth L (timeParameter (L+25) L)+3*L+20
def nativeWidth (L : ℕ) := 6*L+40+2*entryBits L+NumericSafeTrace.angleWidth (L+25) (entryBits L)+(L+25)+6
def instructions (L : ℕ) := 4*L+8+20*L+
  L*(L*(16+300*(L+25+5*L+70)^2)+3+12)+2*(L+25)^2+32*(L+25)+100
def graphSize (L : ℕ) := nativeWidth L+1+559*(nativeWidth L+1)^2*instructions L
def events (L : ℕ) := 12*graphSize L+2*(L+30)
def qubits (L : ℕ) := nativeWidth L+3*graphSize L+(L+30)

private theorem bits_of_power {v b : ℕ} (h : v ≤ 2^b) : v.size≤b+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have hp : 0<2^b := by positivity
  omega

private theorem powers (B : ℕ) (hB : B≤2*(∏ i,d i)) :
    let L := length q d
    let R := sourceDimension (order q)
    let p := FiniteAbelianNumericSource.precision B
    R ≤ 2^(L+1) ∧ B ≤ 2^(L+1) ∧ 4*B ≤ 2^(L+3) ∧ p ≤ L+25 := by
  let L := length q d
  have H := sizes q d
  have hr := (sourceDimension_bounds (order q)).2
  have hq : order q≤2^L := H.1
  have hm : (∏ i,d i)≤2^L := H.2
  have b : B ≤ 2^(L+1) := by rw [pow_succ]; omega
  have four : 4*B≤2^(L+3) := by rw [show L+3=(L+1)+2 by omega,pow_add]; norm_num; omega
  have hp := NumericSamplerResources.precision_of_power_bound B (L+1) b
  refine ⟨?_,b,four,?_⟩
  · change sourceDimension (order q) ≤ 2^(L+1)
    rw [pow_succ]; omega
  · unfold FiniteAbelianNumericSource.precision; dsimp only [L] at hp; omega

private theorem scale_width (B : ℕ) (hB : B≤2*(∏ i,d i)) :
    scaledBits q d a (FiniteAbelianNumericSource.precision B) B ≤ entryBits (length q d) := by
  let L := length q d
  let p := FiniteAbelianNumericSource.precision B
  let M := (List.ofFn d).prod
  let Q := (List.ofFn q).prod
  have H := powers q d B hB
  have h₁ := scalar_unit (4*B)
  have h₂ := bits_of_power H.2.2.1
  have hb := branch_width q d a p
  have mono : coefficientWidth L (timeParameter p L) ≤ coefficientWidth L (timeParameter (L+25) L) := by
    unfold coefficientWidth avgWidth prodWidth rootWidth timeParameter
    have := H.2.2.2
    gcongr
  have sizes' := sizes q d
  have hm : M≤2^L := by simpa [M,L,List.prod_ofFn] using sizes'.2
  have hq : Q≤2^L := by simpa [Q,L,List.prod_ofFn] using sizes'.1
  have diff := Int.natAbs_sub_le (M:ℤ) (Q:ℤ)
  simp only [Int.natAbs_natCast] at diff
  have hd : ((M:ℤ)-(Q:ℤ)).natAbs≤2^(L+1) := by rw [pow_succ]; omega
  have hs := bits_of_power hd
  have dcw : literalBits (FiniteAbelianLoaderProgram.dc q d)≤L+4 := by
    simp only [literalBits,FiniteAbelianLoaderProgram.dc,Int.natAbs_zero]
    have h1 : (1:ℕ).size=1 := by decide
    have h0 : (0:ℕ).size=0 := by decide
    dsimp only [M,Q] at hs
    omega
  dsimp only [entryBits,scaledBits,coefficientBits]
  dsimp only [p,L] at *
  omega

theorem width_bound (B : ℕ) (hB : B≤2*(∏ i,d i)) :
    loaderWidth q d a (FiniteAbelianNumericSource.precision B) B (sourceDimension (order q)) ≤ nativeWidth (length q d) := by
  let L := length q d
  let R := sourceDimension (order q)
  let p := FiniteAbelianNumericSource.precision B
  have H := powers q d B hB
  have hr := bits_of_power H.1
  have hrl := log2_le_of_le_power _ _ H.1
  have hq := (sizes q d).1
  have hqs := bits_of_power hq
  have hql := log2_le_of_le_power _ _ hq
  have sc := scale_width q d a B hB
  have ha : NumericSafeTrace.angleWidth p (scaledBits q d a p B) ≤ NumericSafeTrace.angleWidth (L+25) (entryBits L) := by
    unfold NumericSafeTrace.angleWidth RawNumericBounds.rawAngleBits
    have hp := H.2.2.2
    gcongr
  unfold loaderWidth FiniteAbelianLoaderWidth.width FiniteAbelianDigitProgram.rangeBits CoefficientProgramSafe.insideWidth
    nativeWidth QuantumAngleEncoding.width
  simp only [List.prod_ofFn]
  dsimp only [L,R,p] at *
  omega

theorem steps_bound (B : ℕ) (hB : B≤2*(∏ i,d i)) :
    FiniteAbelianNativeAngles.work (k:=k) d (FiniteAbelianNumericSource.precision B) ≤ instructions (length q d) := by
  let L := length q d
  let p := FiniteAbelianNumericSource.precision B
  have hp := (powers q d B hB).2.2.2
  have hl := log2_le_of_le_power _ _ (sizes q d).2
  have hk : k+m+(∑ i,d i)≤L := by unfold L length; omega
  have ht : p+(∏ i,d i).log2+1+2*m+1+2*k+1+65 ≤ L+25+5*L+70 := by dsimp [p,L] at *; omega
  simp only [FiniteAbelianNativeAngles.work,FiniteAbelianCompiledCoefficient.work,
    FiniteAbelianCompiledCoefficient.rootCost,List.prod_ofFn,List.sum_ofFn,instructions]
  have hm : (∑ i,d i)*(k*(16+300*(p+(∏ i,d i).log2+1+2*m+1+2*k+1+65)^2)+3+12) ≤
      L*(L*(16+300*(L+25+5*L+70)^2)+3+12) := by
    gcongr <;> omega
  have hh : p^2 ≤ (L+25)^2 := Nat.pow_le_pow_left hp 2
  dsimp only [L,p] at *
  omega

theorem graph_bound (B : ℕ) (hB : B≤2*(∏ i,d i)) (beta : Bool) :
    let p := FiniteAbelianNumericSource.precision B
    let R := sourceDimension (order q)
    (graph q d a p B R beta).aig.decls.size ≤ graphSize (length q d) := by
  let p := FiniteAbelianNumericSource.precision B
  let R := sourceDimension (order q)
  let w := loaderWidth q d a p B R
  let g := lowered q d a p B R beta
  have h := compiled_size g.code
  have hc := g.code.cost_bound
  have hl := lower_steps (w:=w) (builder q d a p B beta).code (fun i => i)
  have hs := builder_steps q d a p B beta
  have c := Nat.mul_le_mul_left (43*(w+1)^2) hl
  have c' := Nat.mul_le_mul_left (559*(w+1)^2) hs
  change g.code.steps≤_ at hl
  change 43*(w+1)^2*g.code.steps ≤ _ at c
  change (graph q d a p B R beta).aig.decls.size ≤ _ at h
  have hg : (graph q d a p B R beta).aig.decls.size ≤ w+1+559*(w+1)^2*FiniteAbelianNativeAngles.work (k:=k) d p := by
    change g.code.cost ≤ 43*(w+1)^2*g.code.steps at hc
    change _ ≤ 1*w+1+g.code.cost at h
    nlinarith
  apply hg.trans
  unfold graphSize
  gcongr
  all_goals first | exact width_bound q d a B hB | exact steps_bound q d B hB

theorem native_bounds (B : ℕ) (hB : B≤2*(∏ i,d i)) (beta : Bool) :
    let p := FiniteAbelianNumericSource.precision B
    let R := sourceDimension (order q)
    (circuit q d a p B R beta).eventCost.card ≤ events (length q d) ∧
    physicalBits q d a p B R beta ≤ qubits (length q d) := by
  have hw := width_bound q d a B hB
  have hs := steps_bound q d B hB
  have hp := (powers q d B hB).2.2.2
  have hg := graph_bound q d a B hB beta
  constructor
  · apply (circuit_event_bound q d a _ _ _ beta).trans
    unfold events graphSize QuantumAngleEncoding.width
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 559 h1) hs
    omega
  · unfold physicalBits qubits QuantumAngleEncoding.width
    dsimp only at hg ⊢
    omega

end
end PESS.FiniteAbelianLoaderCost
