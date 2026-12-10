import Analysis.QRACMConcretePayload
import Analysis.QRACMConcreteRadius
import Analysis.QRACMFarBudget

/-! Far-regime work needed to materialize the captured pivot word arrays
from the ordinary indexed rows. -/
namespace PESS.QRACMConcreteCaptureBudget

open QRACMConcretePayload ResidueFamily ConcreteDictionary PivotAccess

set_option maxHeartbeats 1500000

noncomputable section

variable {ws os : List ℕ} (C : Parameters ws os)

def coeff : ℕ := (3*ws.length+10)*C.labels*(16*C.w)*2^9*(ws.length+1)+2*C.labels+2

/-- The extra capture setup is a sparse pass at the far exponent,
including the conversion to native lookup arrays. -/
theorem capture_exponent (n : ℕ) (fits : ws.length≤QRACMFarBudget.block n)
    (radius : C.d=ws.length/10) (z : C.Settings) (kind : Mode) :
    (captureWork C z kind:ℝ)≤(coeff C:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let U := otherScale ws.length C.d
  let F := (3*ws.length+10)*C.labels*(16*C.w)
  let G := 2*C.labels+2
  have cards : captureWork C z kind≤F*U+G := by
    apply (capture_work C z kind).trans
    have hb := pivot_bound C.distance C.w
    unfold F U G
    calc
      _ ≤ (3*ws.length+10)*(C.labels*(16*C.w*otherScale ws.length C.d))+2*C.labels+2 := by gcongr
      _ = _ := by ring
  have fw : (ws.length:ℝ)≤QRACMFarBudget.block n := by exact_mod_cast fits
  have e : (2:ℝ)^(11*(ws.length:ℝ)/20)≤E :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (QRACMFarBudget.exponent_bounds 1 1 n).1
  have u : (U:ℝ)≤(2:ℝ)^9*(ws.length+1)*E := by
    unfold U
    rw [radius]
    exact (QRACMConcreteRadius.scales ws.length).2.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  calc
    _ ≤ (F:ℝ)*U+G := by exact_mod_cast cards
    _ ≤ (F:ℝ)*(2^9*(ws.length+1)*E)+(G:ℝ)*E :=
      add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) (le_mul_of_one_le_right (by positivity) one)
    _ = _ := by unfold F G E coeff; push_cast; ring

def physicalCoeff : ℕ := physicalRowFactor C*C.labels*(16*C.w)*2^9*(ws.length+1)+
  C.labels*(ws.length+ws.sum.size+7)+2

/-- The measured physical bank setup, including both counted construction
passes where used and the sparse captured arrays, fits the far scale. -/
theorem physical_exponent (n : ℕ) (fits : ws.length≤QRACMFarBudget.block n)
    (radius : C.d=ws.length/10) (z : C.Settings) (kind : Mode) :
    (physicalSetupWork C z kind:ℝ)≤(physicalCoeff C:ℝ)*2^(11*(n:ℝ)/50) := by
  let E := (2:ℝ)^(11*(n:ℝ)/50)
  let U := otherScale ws.length C.d
  let F := physicalRowFactor C*C.labels*(16*C.w)
  let G := C.labels*(ws.length+ws.sum.size+7)+2
  have cards : physicalSetupWork C z kind≤F*U+G := by
    apply (physical_setup_work C z kind).trans
    have hb := pivot_bound C.distance C.w
    unfold F U G
    calc
      _ ≤ physicalRowFactor C*(C.labels*(16*C.w*otherScale ws.length C.d))+
          C.labels*(ws.length+ws.sum.size+7)+2 := by gcongr
      _ = _ := by ring
  have fw : (ws.length:ℝ)≤QRACMFarBudget.block n := by exact_mod_cast fits
  have e : (2:ℝ)^(11*(ws.length:ℝ)/20)≤E :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (QRACMFarBudget.exponent_bounds 1 1 n).1
  have u : (U:ℝ)≤(2:ℝ)^9*(ws.length+1)*E := by
    unfold U
    rw [radius]
    exact (QRACMConcreteRadius.scales ws.length).2.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have one : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  calc
    _ ≤ (F:ℝ)*U+G := by exact_mod_cast cards
    _ ≤ (F:ℝ)*(2^9*(ws.length+1)*E)+(G:ℝ)*E :=
      add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) (le_mul_of_one_le_right (by positivity) one)
    _ = _ := by unfold F G E physicalCoeff; push_cast; ring

end
end PESS.QRACMConcreteCaptureBudget
