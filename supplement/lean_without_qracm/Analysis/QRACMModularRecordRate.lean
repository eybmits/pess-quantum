import Analysis.QRACMModularPhaseWork
import Analysis.QRACMConcreteRecordWork

/-! The retained validated witness reader has the modular storage exponent.
The prime and the complementary quotient enter different parts of the table. -/
namespace PESS.QRACMModularRecordRate
open QRACMModularReaderLayout QRACMConcretePhaseWork QRACMModularPhaseWork
open QRACMConcretePayload QRACMModularSearchRate FiniteAbelianPolynomial PESSProof.Dictionary
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

def sizeFactor (n : ℕ) :=
  let w := QRACMModularSearchRate.W n
  4000*w + (9*n+2)*(4*(n+1)+1) + (64000*w^2)*(19+2*w+n)+1

def factor (n : ℕ) := 8*sizeFactor n*(2^30+2^9*(n+1)+1)

theorem polynomial : Bounded factor := by
  let V := variable_bound
  have K : Bounded QRACMModularSearchRate.W := bound_of% 1000*(1+3*(V+1)*(2*V))
  have S : Bounded sizeFactor := bound_of% 4000*K+(9*V+2)*(4*(V+1)+1)+(64000*K^2)*(19+2*K+V)+1
  exact bound_of% 8*S*(1073741824+512*(V+1)+1)

variable {ws os : List ℕ} (C : ResidueFamily.Parameters ws os) (z : C.Settings) (q : ℕ) [NeZero q]
local notation "h₀" => ws.length
local notation "ell" => ws.length+os.length
local notation "d₀" => ws.length/10
omit [NeZero q] in
theorem retained (radius : C.d=ws.length/10) (kw : C.w≤QRACMModularSearchRate.W (ell))
    (shortest : 2^(ws.length+os.length)≤2*q) (balance : ws.length≤os.length+1) :
    ((2*QRACMConcretePhaseWork.records C z .exact:ℕ):ℝ)≤
      (factor (ell):ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  let W := QRACMModularSearchRate.W (ell)
  let A := ws.length.choose (d₀)
  let B := 2^ws.length/A
  let S := A+B+1
  have hs : 1≤S := Nat.le_add_left 1 (A+B)
  have blog := QRACMConcreteWidthWork.bankLog C z .exact
  have prime : z.1.1.val≤2*A := by simpa only [radius,A] using C.short z.1.1.val z.1.1.property
  have piv : PivotAccess.pivotCap h₀ (d₀) C.w≤16*C.w*B :=
    ConcreteDictionary.pivot_bound (Nat.div_le_self ..) _
  have banks := QRACMConcretePayload.bank_cells C z .exact
  rw [radius] at banks
  have widthSize : C.w.size≤W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans kw
  have bankFit : bank C z .exact≤64000*W^2*S := calc
    _ ≤ (4000*C.w)*(16*C.w*B) := banks.trans (Nat.mul_le_mul_left _ piv)
    _ ≤ (4000*W)*(16*W*S) := by gcongr; exact (Nat.le_add_left B A).trans (Nat.le_succ _)
    _ = _ := by ring
  have modFit : 2*CorrectionAccess.modulus ws z.1.1.val+1≤(4*((ell)+1)+1)*S := by
    have H := Nat.mul_le_mul (by omega : ws.length+1≤(ell)+1) (prime.trans (Nat.mul_le_mul_left 2 (show A≤S from (Nat.le_add_right A B).trans (Nat.le_succ _))))
    change 2*((h₀+1)*z.1.1.val)+1≤_
    nlinarith only [H,hs]
  have logFit : (bank C z .exact).log2+2≤19+2*W+(ell) := by change (searchBank C z .exact).entries.keys.length.log2+2≤_; omega
  have label : C.labels≤4000*W*S := calc
    _ ≤4000*W := Nat.mul_le_mul_left _ kw
    _ ≤_ := Nat.le_mul_of_pos_right _ (by dsimp only [S]; omega)
  have size : QRACMConcretePhaseWork.records C z .exact≤sizeFactor (ell)*S := by
    have first := Nat.mul_le_mul (by omega : 3*(2*h₀+os.length)+2≤9*(ell)+2) modFit
    have second := Nat.mul_le_mul bankFit logFit
    change C.labels+_+bank C z .exact*((bank C z .exact).log2+2)+1≤_
    change _≤(4000*W+(9*(ell)+2)*(4*((ell)+1)+1)+(64000*W^2)*(19+2*W+(ell))+1)*S
    nlinarith only [label,first,second,hs]
  let X := (2:ℝ)^(11*(ws.length:ℝ)/20)
  have scales := QRACMConcreteRadius.scales ws.length
  have one : 1≤X := Real.one_le_rpow (by norm_num) (by positivity)
  have pwr : X≤4*(q:ℝ)^((11:ℝ)/40) := by
    apply le_trans _ (prefix_rate shortest)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (ws.length:ℝ)≤os.length+1 := by exact_mod_cast balance
    push_cast; linarith
  have boundS : (S:ℝ)≤((2:ℝ)^30+2^9*((ell:ℕ)+1)+1)*X := by
    have L := mul_le_mul_of_nonneg_right (by exact_mod_cast (show ws.length+1≤(ell)+1 by omega) :
      (ws.length:ℝ)+1≤((ell:ℕ):ℝ)+1) (by positivity : 0≤(2:ℝ)^9*X)
    dsimp only [S]; push_cast
    have aBound : (A:ℝ)≤(2:ℝ)^30*X := scales.1
    have bBound : (B:ℝ)≤(2:ℝ)^9*(ws.length+1)*X := scales.2
    nlinarith only [aBound,bBound,one,L]
  calc
    _ ≤ 2*((sizeFactor (ell):ℝ)*(S:ℝ)) := by exact_mod_cast Nat.mul_le_mul_left 2 size
    _ ≤ 2*((sizeFactor (ell):ℝ)*(((2:ℝ)^30+2^9*((ell:ℕ)+1)+1)*(4*(q:ℝ)^((11:ℝ)/40)))) := by
      gcongr; exact boundS.trans (mul_le_mul_of_nonneg_left pwr (by positivity))
    _ = _ := by unfold factor; push_cast; ring
end
end PESS.QRACMModularRecordRate
