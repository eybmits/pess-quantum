import Analysis.QRACMPhysicalMarkerBudget
import Analysis.QRACMModularRecordRate

/-! Captured records of a complete half marker. Both original-mask
validation and reconstruction add no further table. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared QRACMConcreteWidthWork QRACMModularSearchRate FiniteAbelianPolynomial
open PivotAccess WindowCappedPivot CorrectionAccess TableWordProgram
open QRACMConcretePivotRows
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def scale (h : ℕ) := h.choose (h/10) + 2^h / h.choose (h/10) + 1
def scaleFactor (n : ℕ) := (2^30+2^9*(n+1)+1)*4

theorem scale_poly : Bounded scaleFactor := by
  let V := variable_bound
  exact bound_of% (1073741824+512*(V+1)+1)*4

theorem scale_le (h n q : ℕ) (len : h≤n) (balance : 2*h≤n+1) (shortest : 2^n≤2*q) :
    (scale h:ℝ) ≤ (scaleFactor n:ℝ)*(q:ℝ)^((11:ℝ)/40) := by
  let X := (2:ℝ)^(11*(h:ℝ)/20)
  have scales := QRACMConcreteRadius.scales h
  have one : 1≤X := Real.one_le_rpow (by norm_num) (by positivity)
  have pwr : X≤4*(q:ℝ)^((11:ℝ)/40) := by
    apply le_trans _ (prefix_rate shortest)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h' : 2*(h:ℝ)≤n+1 := by exact_mod_cast balance
    linarith
  have bound : (scale h:ℝ)≤((2:ℝ)^30+2^9*(n+1)+1)*X := by
    have L := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ len :
      (h:ℝ)+1≤(n:ℝ)+1) (by positivity : 0≤(2:ℝ)^9*X)
    unfold scale
    push_cast
    have a : (h.choose (h/10):ℝ)≤(2:ℝ)^30*X := scales.1
    have b : ((2^h / h.choose (h/10):ℕ):ℝ)≤(2:ℝ)^9*(h+1)*X := scales.2
    nlinarith only [a,b,one,L]
  refine bound.trans ((mul_le_mul_of_nonneg_left pwr (by positivity)).trans_eq ?_)
  unfold scaleFactor
  push_cast
  ring

variable (ws : List ℕ) (d : ℕ) (z : Settings ws d)
def bankRecords : ℕ :=
  let size := (index ws.sum (halfRows ws d z)).entries.keys.length
  4000*SmallSchedule.w ws d + (6*ws.length+2)*(2*modulus ws z.1.val+1) +
    (size*(size.log2+2)+1)

theorem marker_records {q w n : ℕ} [NeZero q] (r lift row rank : Fin n) :
    (halfMarkerCode (w:=w) (q:=q) ws d z r lift row rank).code.capturedRecords = bankRecords ws d z := by
  let p := halfPivotCode (w:=w) (q:=q) ws d z r lift row rank
  let c := halfCorrection (w:=w) (q:=q) ws d z r lift row rank
  let carry := halfPivotCarry (w:=w) (q:=q) ws d z r lift row rank
  let x := QRACMConcreteReconstruct.code (w:=w) ws.length (carry c.flag) p.result (c.choices.map carry)
  simp only [halfMarkerCode, Program.capturedRecords_append,QRACMConcreteValidateWord.keyCode_records]
  change (p.code.append x.code).capturedRecords + 0 + 0 = _
  have hz : x.code.capturedRecords = 0 := QRACMConcreteReconstruct.records ..
  rw [Program.capturedRecords_append,hz,add_zero,add_zero,add_zero]
  simp only [p,halfPivotCode,Program.capturedRecords_append,
    QRACMConcreteCorrectionKey.records,halfCorrection_records,rowCode_records,add_zero]
  unfold bankRecords
  rfl

variable (n : ℕ) (len : ws.length≤n) (sm : ws.sum.size≤2*n)
local notation "d₀" => (ws.length/10)

theorem prime_le (t : Settings ws d₀) : t.1.val ≤ 2*scale ws.length := by
  have p := ((ConcretePrimes.mem _ _).mp t.1.property).1
  apply p.trans
  apply (ConcretePrimes.ceiling (Nat.choose_pos (Nat.div_le_self ws.length 10))).trans
  exact Nat.mul_le_mul_left 2 ((Nat.le_add_right ..).trans (Nat.le_succ _))

include len sm
theorem pivot_le :
    pivotCap ws.length d₀ (SmallSchedule.w ws d₀) ≤ 16*W n*scale ws.length := by
  apply (ConcreteDictionary.pivot_bound (Nat.div_le_self ..) _).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (schedule_le ws d₀ n len sm))
    ((Nat.le_add_left ..).trans (Nat.le_succ _))

theorem bank_bound (t : Settings ws d₀) :
    bankRecords ws d₀ t ≤ QRACMModularRecordRate.sizeFactor n * scale ws.length := by
  let S := scale ws.length
  let b := (index ws.sum (halfRows ws d₀ t)).entries.keys.length
  have hp := prime_le ws t
  have hs : 1≤S := Nat.le_add_left _ _
  have kw := schedule_le ws d₀ n len sm
  have cells : b ≤ 64000*W n^2*S := calc
    _ ≤ _ := bank_cells ws d₀ t
    _ ≤ (4000*W n)*(16*W n*S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ kw) (pivot_le ws n len sm)
    _ = _ := by ring
  have log : b.log2+2≤19+2*W n+n := by
    have h := (log2_le_size b).trans (bank_size ws d₀ n len sm t)
    omega
  have mod : 2*modulus ws t.1.val+1≤(4*(n+1)+1)*S := by
    have H := Nat.mul_le_mul (Nat.succ_le_succ len) hp
    change 2*((ws.length+1)*t.1.val)+1≤_
    change _ ≤ (n+1)*(2*S) at H
    nlinarith only [H,hs]
  have a : 4000*SmallSchedule.w ws d₀≤4000*W n*S :=
    (Nat.mul_le_mul_left _ kw).trans (Nat.le_mul_of_pos_right _ hs)
  have first := Nat.mul_le_mul (by omega : 6*ws.length+2≤9*n+2) mod
  have second := Nat.mul_le_mul cells log
  change 4000*SmallSchedule.w ws d₀+_+(b*(b.log2+2)+1)≤
    (4000*W n+(9*n+2)*(4*(n+1)+1)+(64000*W n^2)*(19+2*W n+n)+1)*S
  nlinarith only [a,first,second,hs]

end
end PESS.QRACMPhysicalBudget
