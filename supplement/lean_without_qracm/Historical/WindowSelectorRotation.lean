import Historical.WindowSelectorInputs
import PESS.QuantumNumericLoader
import PESS.NativeNumericExecution

/-! Link the selected and branch-masked rational values with the half-spectrum
and the vendor's checked three-rotation dyadic loader. For the dyadic schedule
B=2s² the normalization 4√(2B) is the positive integer 8s. -/
namespace PESS.PaperWindowSelectorRotation
open scoped BigOperators
open PaperWindowSelector PaperWindowCompare PaperWindowHalves QuantumPreparation QuantumAmplification
open QuantumExcessExecution
variable {q m n : ℕ} [NeZero q]

theorem pick_eq (l r : ZMod q → Pair) (k : ZMod q) : pick k.val (l k) (r k)=choose l r k := by
  have hz : k.val=0 ↔ k=0 := by
    constructor
    · intro h; rw [←ZMod.natCast_zmod_val k,h];simp
    · intro h;simp [h]
  simp only [pick,choose,hz]

private theorem coordinates (x y : ℤ) (den : ℕ) (hd : 0<den) :
    RationalComplex.value (RawNumeric.Pair.mk x y den hd).value =
      ((x:ℂ)+(y:ℂ)*Complex.I)/(den:ℂ) := by
  simp [RawNumeric.Pair.value,RationalComplex.value];ring

private theorem number_value (bits k : ℕ) (dc : ℤ) (den scale : ℕ) (hd : 0<den) (hs : 0<scale)
    (l r : Pair) (j : Bool) :
    RationalComplex.value (number bits k dc den scale hd hs l r j).value =
      if j=pick k l r then RationalComplex.value (unscaled bits k dc den hd l r).value/(scale:ℂ) else 0 := by
  cases h : unscaled bits k dc den hd l r with
  | mk x y t ht =>
    by_cases hj : j=pick k l r <;>
      simp only [number,h,hj,ite_true,ite_false,coordinates,Nat.cast_mul] <;> simp [div_div]

private theorem scalar_pair (bits : ℕ) (x : Pair) :
    ((x.1:ℂ)+(x.2:ℂ)*Complex.I)/((2:ℂ)^bits) = realize bits x := by
  have h : realize bits x = (((x.1:ℝ)/(2:ℝ)^bits:ℝ):ℂ)+(((x.2:ℝ)/(2:ℝ)^bits:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [realize,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
  rw [h]; push_cast; ring

def correction {u v : Type*} [Fintype u] [Fintype v] (q : ℕ) : ℤ :=
  Fintype.card u * Fintype.card v - (q:ℤ)

noncomputable def amplitude {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (bits : ℕ) (l r : ZMod q → Pair) (scale : ℕ) (hs : 0<scale) (z : Bool × ZMod q) : RawNumeric.Pair :=
  number bits z.2.val (correction (u:=U) (v:=V) q) (Fintype.card V) scale Fintype.card_pos hs (l z.2) (r z.2) z.1

variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
variable (a : U → ZMod q) (b : V → ZMod q) (l r : ZMod q → Pair)

theorem amplitude_value (bits scale : ℕ) (hs : 0<scale) (z : Bool × ZMod q) :
    RationalComplex.value (amplitude (U:=U) (V:=V) bits l r scale hs z).value =
      if z.1=choose l r z.2 then approxLoad a b l r bits z.2/(scale:ℂ) else 0 := by
  rcases z with ⟨j,k⟩
  rw [amplitude,number_value,pick_eq]
  by_cases hk : k=0
  · subst k; simp [unscaled,approxLoad,loadFactor,product_formula,coordinates,correction]
  · have hk' : k.val≠0 := by intro h;apply hk;rw [←ZMod.natCast_zmod_val k,h];simp
    simp only [unscaled,ite_eq_right hk',approxLoad,ite_eq_right hk,pick_eq]
    cases choose l r k <;> simp [coordinates,scalar_pair]

theorem normalization (s : ℕ) : 4*Real.sqrt (2*(2*(s:ℝ)^2)) = (8*s:ℕ) := by
  have h : 2*(2*(s:ℝ)^2)=(2*s)^2 := by ring
  rw [h,Real.sqrt_sq (by positivity)]; push_cast;ring

/-- Under a correct excess budget and the explicit comparison slack the
literal selector's rational output lies in the certified interval of the
native angle calculator and equals the ideal numerical coefficient. -/
theorem normalized (hq : q≤Fintype.card U*Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (bits s : ℕ) (hs : 0<s) {ε : ℝ} (he : 0≤ε) (acc : Accurate a b l r bits ε)
    (bound : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤2*(s:ℝ)^2)
    (slack : 3*ε≤Real.sqrt (2*(2*(s:ℝ)^2))) (z : Bool × ZMod q) :
    let B := 2*(s:ℝ)^2
    let x := amplitude (U:=U) (V:=V) bits l r (8*s) (by positivity) z
    RationalComplex.value x.value = selectedAmplitude l r B (approxLoad a b l r bits) z ∧
      NumericClipping.normSquare x.value ≤ 4/9 := by
  intro B x
  have hz := (no_clipping a b l r hq hUV bits he acc (by dsimp [B];positivity : 0<B) bound slack z.2).2
  have eqS : ((4*Real.sqrt (2*B):ℝ):ℂ) = ((8*s:ℕ):ℂ) := by
    rw [show 4*Real.sqrt (2*B)=((8*s:ℕ):ℝ) from normalization s,Complex.ofReal_natCast]
  have hv : RationalComplex.value x.value =
      if z.1=choose l r z.2 then approxLoad a b l r bits z.2/((4*Real.sqrt (2*B):ℝ):ℂ) else 0 := by
    rw [eqS];exact amplitude_value a b l r bits (8*s) (by positivity) z
  constructor
  · rw [hv,selectedAmplitude,clip_eq _ hz]
  · apply (Rat.cast_le (K:=ℝ)).mp
    rw [NumericClipping.normSquare_value,hv]
    norm_num only [Rat.cast_div,Rat.cast_ofNat]
    split
    · exact hz.trans (by norm_num)
    · norm_num

/-- Three concrete dyadic rotations from the numerical library accept the
actual branch-masked numerator/denominator returned by the comparator. -/
theorem rotation_error (hq : q≤Fintype.card U*Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (bits s angleBits : ℕ) (hs : 0<s) {ε : ℝ} (he : 0≤ε) (acc : Accurate a b l r bits ε)
    (bound : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a b)):ℝ)≤2*(s:ℝ)^2)
    (slack : 3*ε≤Real.sqrt (2*(2*(s:ℝ)^2))) (v : State ((Bool × ZMod q) × Bool)) :
    let B := 2*(s:ℝ)^2
    let f := fun z => (amplitude (U:=U) (V:=V) bits l r (8*s) (by positivity) z).value
    ‖QuantumStateMetric.vector (QuantumNumericLoader.unitary angleBits f v -
      controlledLoad (selectedAmplitude l r B (approxLoad a b l r bits)) v)‖ ≤
        34*(1/2:ℝ)^angleBits*‖QuantumStateMetric.vector v‖ := by
  intro B f
  have h := fun z => normalized a b l r hq hUV bits s hs he acc bound slack z
  have e : (fun z => RationalComplex.value (f z)) = selectedAmplitude l r B (approxLoad a b l r bits) :=
    funext (fun z => (h z).1)
  rw [←e]
  exact QuantumNumericLoader.unitary_error angleBits f (fun z => (h z).2) v

end PESS.PaperWindowSelectorRotation
