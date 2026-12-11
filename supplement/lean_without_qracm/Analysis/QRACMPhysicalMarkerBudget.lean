import Analysis.QRACMPreparedJointBudget
import Analysis.QRACMPreparedTapeCaptureCost
import Analysis.QRACMModularPhaseWork

/-! Uniform polynomial width and length of the actual half markers,
including every seed, dictionary size and correction decoder. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QRACMConcreteWidthWork QRACMModularSearchRate FiniteAbelianPolynomial
open PivotAccess WindowCappedPivot CorrectionAccess CountingDigits CountingEncoding
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def markerSteps (n : ℕ) := 44*n + 26*(17+2*W n+n+1)+50
def markerWidth (n : ℕ) := 100+30*n+6*W n

theorem W_poly : Bounded W := by
  let V := variable_bound
  exact bound_of% 1000*(1+3*(V+1)*(2*V))

theorem marker_polynomials : Bounded markerSteps ∧ Bounded markerWidth := by
  let V := variable_bound
  let K := W_poly
  exact ⟨bound_of% 44*V+26*(17+2*K+V+1)+50,bound_of% 100+30*V+6*K⟩

variable (ws : List ℕ) (d n : ℕ)
variable (len : ws.length ≤ n) (sm : ws.sum.size ≤ 2*n)
local notation "w₀" => SmallSchedule.w ws d
local notation "b₀" => pivotCap ws.length d (SmallSchedule.w ws d)

include len sm in
theorem schedule_le : w₀ ≤ W n := by
  apply (ConcretePrimes.cap_in_input_bits (h:=ws.length) (d:=d) ws.sum.size).trans
  unfold W ConcreteDense.width
  gcongr

include len sm in
theorem pivot_size : (b₀).size ≤ 5+W n+n := by
  have a := Nat.size_le_size (Nat.div_le_self (8*w₀*2^ws.length) (ws.length.choose d))
  have b := size_mul_le (8*w₀) (2^ws.length)
  have c := size_mul_le 8 w₀
  have g : (w₀).size ≤ W n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (schedule_le ws d n len sm)
  rw [Nat.size_pow] at b
  change (8*w₀).size ≤ 4+(w₀).size at c
  unfold pivotCap
  omega

variable (z : Settings ws d)

theorem bank_cells : (QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length ≤ (4000*w₀)*b₀ := by
  let _ := halfEmptyPrime_ne ws d z
  apply QRACMConcretePivotRows.cells_bound
  intro i
  exact (QRACMConcretePivotWord.pivot_row_size ws _).trans (enumeration_cap ..)

include len sm in
theorem bank_size : ((QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length).size ≤ 17+2*W n+n := by
  have a := Nat.size_le_size (bank_cells ws d z)
  have b := size_mul_le (4000*w₀) b₀
  have c := size_mul_le 4000 w₀
  have g : (w₀).size ≤ W n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (schedule_le ws d n len sm)
  have e := pivot_size ws d n len sm
  change (4000*w₀).size ≤ 12+(w₀).size at c
  omega

include len sm in
theorem step_bound : halfMarkerStepBound ws d z ≤ markerSteps n := by
  have h := (log2_le_size (QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length).trans (bank_size ws d n len sm z)
  unfold halfMarkerStepBound markerSteps
  omega

include len sm in
theorem width_bound (hd : d≤ws.length) (q : ℕ) (small : q<2^n) :
    halfMarkerWidth ws d q z ≤ markerWidth n := by
  let _ := halfPrime_ne ws d z
  let p := z.1.val
  have ps : p.size ≤ n+2 := by
    have H := ((ConcretePrimes.mem _ _).mp z.1.property).1
    change p ≤ 2^(ws.length.choose d).size at H
    have C := Nat.size_le_size (Nat.choose_le_two_pow ws.length d)
    rw [Nat.size_pow] at C
    apply Nat.size_le.mpr
    exact H.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have modulusLog := log2_le_size (2*modulus ws p)
  have modulusSize : (2*modulus ws p).size≤2+(modulus ws p).size := size_mul_le ..
  have primeSize : (modulus ws p).size≤(ws.length+1).size+p.size := size_mul_le ..
  have lengthSize : (ws.length+1).size≤ws.length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have decode : BinWordDecoder.width (bin ws [] p d 0) ≤ 5*n+8 := by
    change bitLength (digits ws [] p) + (2*modulus ws p).log2 + 3 ≤ _
    rw [(IntegerRunResources.digit_lengths ws [] p).1,List.length_nil]
    omega
  have key := size_add_le ws.sum q
  have signed := size_add_le (2*ws.sum) q
  have double : (2*ws.sum).size≤2+ws.sum.size := size_mul_le ..
  have qs := Nat.size_le.mpr small
  have sz : (w₀).size ≤ W n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (schedule_le ws d n len sm)
  have label : (4000*w₀).size ≤ 12+(w₀).size := size_mul_le ..
  have corr : (correctionCap d 0 w₀).size ≤ 5+W n+n := by
    unfold correctionCap
    rw [pow_zero,mul_one]
    have a := size_mul_le (8*w₀) (2^d)
    have b : (8*w₀).size ≤ 4+(w₀).size := size_mul_le ..
    rw [Nat.size_pow] at a
    omega
  have packed := size_mul_le (4000*w₀) (ws.sum+1)
  have sumInc := size_add_le ws.sum 1
  have bank := bank_size ws d n len sm z
  have bankInc := size_add_le (QRACMConcretePivotRows.index ws.sum (halfRows ws d z)).entries.keys.length 1
  rw [Nat.size_one] at bankInc sumInc
  unfold halfMarkerWidth markerWidth
  change _ + BinWordDecoder.width (bin ws [] p d 0) ≤ _
  omega

end
end PESS.QRACMPhysicalBudget
