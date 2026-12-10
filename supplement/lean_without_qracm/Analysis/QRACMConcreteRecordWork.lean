import Analysis.QRACMConcretePhaseWork
import Analysis.QRACMConcreteWidthWork
import Analysis.QRACMConcreteRadius
import Analysis.QRACMFarBudget

/-! Read-only storage of the coherent reader. These counts include every
captured table reference in the literal program. -/
namespace PESS.QRACMConcreteRecordWork

open QRACMConcreteTable QRACMConcretePayload QRACMConcretePhaseWork
open ResidueFamily PivotAccess CorrectionAccess ConcreteDictionary

set_option maxHeartbeats 1500000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def paramCount : ℕ := 3*(2*ws.length+os.length)+2

def correctionScale : ℕ := paramCount (ws:=ws) (os:=os)*4*(ws.length+1)

def pivotScale : ℕ := C.labels*(16*C.w)*(19+2*C.w.size+ws.length)

def fixedRecords : ℕ := C.labels+paramCount (ws:=ws) (os:=os)+1

/-- The arithmetic ranker uses the first prime scale, and the sparse
binary search uses the complementary pivot scale. -/
theorem table_records (z : C.Settings) (kind : Mode) :
    QRACMConcretePhaseWork.records C z kind≤correctionScale (ws:=ws) (os:=os)*ws.length.choose C.d+
      pivotScale C*otherScale ws.length C.d+fixedRecords C := by
  let n := paramCount (ws:=ws) (os:=os)
  let R := ws.length.choose C.d
  let U := otherScale ws.length C.d
  let b := bank C z kind
  have p := C.short _ z.1.1.property
  have a : 2*modulus ws z.1.1.val+1≤4*(ws.length+1)*R+1 := by
    change 2*((ws.length+1)*z.1.1.val)+1≤_
    have hp : z.1.1.val≤2*R := p
    calc
      _ ≤ 2*((ws.length+1)*(2*R))+1 := by gcongr
      _ = _ := by ring
  have bnd : b≤C.labels*(16*C.w)*U := by
    have hb := (bank_cells C z kind).trans (Nat.mul_le_mul_left C.labels (pivot_bound C.distance C.w))
    simpa only [b,bank,U,Nat.mul_assoc] using hb
  have log : b.log2+2≤19+2*C.w.size+ws.length := by
    have h : b.log2≤17+2*C.w.size+ws.length := QRACMConcreteWidthWork.bankLog C z kind
    omega
  calc
    QRACMConcretePhaseWork.records C z kind = C.labels+n*(2*modulus ws z.1.1.val+1)+b*(b.log2+2)+1 := rfl
    _ ≤ C.labels+n*(4*(ws.length+1)*R+1)+(C.labels*(16*C.w)*U)*(19+2*C.w.size+ws.length)+1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n a) _) (Nat.mul_le_mul bnd log)) 1
    _ = _ := by unfold correctionScale pivotScale fixedRecords n R U; ring

/-- Captured table references fit the far exponent for every seed and either
reader mode, including seeds with an empty pivot bank. -/
theorem table_records_exponent (n : ℕ) (fits : ws.length≤QRACMFarBudget.block n)
    (radius : C.d=ws.length/10) (z : C.Settings) (kind : Mode) :
    (QRACMConcretePhaseWork.records C z kind:ℝ)≤
      ((correctionScale (ws:=ws) (os:=os):ℝ)*2^30+(pivotScale C:ℝ)*2^9*(ws.length+1)+(fixedRecords C:ℝ))*
        2^(11*(n:ℝ)/50) := by
  let h := ws.length
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  have fw : (h:ℝ)≤QRACMFarBudget.block n := by exact_mod_cast fits
  have e : (2:ℝ)^(11*(h:ℝ)/20)≤E :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (QRACMFarBudget.exponent_bounds 1 1 n).1
  obtain ⟨hl,hr⟩ := QRACMConcreteRadius.scales h
  have l : (h.choose (h/10):ℝ)≤(2:ℝ)^30*E := hl.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have r : (otherScale h (h/10):ℝ)≤(2:ℝ)^9*(h+1)*E := hr.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have count := table_records C z kind
  rw [radius] at count
  calc
    _ ≤ (correctionScale (ws:=ws) (os:=os):ℝ)*h.choose (h/10)+
        (pivotScale C:ℝ)*otherScale h (h/10)+fixedRecords C := by exact_mod_cast count
    _ ≤ (correctionScale (ws:=ws) (os:=os):ℝ)*(2^30*E)+
        (pivotScale C:ℝ)*(2^9*(h+1)*E)+(fixedRecords C:ℝ)*E := by
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left l (by positivity))
        (mul_le_mul_of_nonneg_left r (by positivity))) (le_mul_of_one_le_right (by positivity) one)
    _ = _ := by unfold h E; ring

end
end PESS.QRACMConcreteRecordWork
