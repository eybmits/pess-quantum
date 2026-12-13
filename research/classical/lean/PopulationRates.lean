import ChildInformation
import OrderedInformation
import BlockCertificates

/-! All numerical tests for the specified sixteen-row probability law. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem boundP1 :
    (268961667:ℝ)/1000000000 ≤ info false 1 ∧ info false 1 ≤ (268961670:ℝ)/1000000000 := by
  have hh := cert_bounds false 1 1268961667 1268961670 (by decide) certP1
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundT1 :
    (-1384199:ℝ)/1000000000 ≤ info true 1 ∧ info true 1 ≤ (-1384198:ℝ)/1000000000 := by
  have hh := cert_bounds true 1 998615801 998615802 (by decide) certT1
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundP2 :
    (439628413:ℝ)/1000000000 ≤ info false 2 ∧ info false 2 ≤ (439628416:ℝ)/1000000000 := by
  have hh := cert_bounds false 2 1439628413 1439628416 (by decide) certP2
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundT2 :
    (-3297277:ℝ)/1000000000 ≤ info true 2 ∧ info true 2 ≤ (-3297276:ℝ)/1000000000 := by
  have hh := cert_bounds true 2 996702723 996702724 (by decide) certT2
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundP4 :
    (675842508:ℝ)/1000000000 ≤ info false 4 ∧ info false 4 ≤ (675842511:ℝ)/1000000000 := by
  have hh := cert_bounds false 4 1675842508 1675842511 (by decide) certP4
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundT4 :
    (-8902121:ℝ)/1000000000 ≤ info true 4 ∧ info true 4 ≤ (-8902120:ℝ)/1000000000 := by
  have hh := cert_bounds true 4 991097879 991097880 (by decide) certT4
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundP8 :
    (951849798:ℝ)/1000000000 ≤ info false 8 ∧ info false 8 ≤ (951849801:ℝ)/1000000000 := by
  have hh := cert_bounds false 8 1951849798 1951849801 (by decide) certP8
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundT8 :
    (-29170927:ℝ)/1000000000 ≤ info true 8 ∧ info true 8 ≤ (-29170925:ℝ)/1000000000 := by
  have hh := cert_bounds true 8 970829073 970829075 (by decide) certT8
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundP15 :
    (1178489563:ℝ)/1000000000 ≤ info false 15 ∧ info false 15 ≤ (1178489567:ℝ)/1000000000 := by
  have hh := cert_bounds false 15 2178489563 2178489567 (by decide) certP15
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

private theorem boundP16 :
    (1197737076:ℝ)/1000000000 ≤ info false 16 ∧ info false 16 ≤ (1197737080:ℝ)/1000000000 := by
  have hh := cert_bounds false 16 2197737076 2197737080 (by decide) certP16
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith

theorem ordered_rates :
    (∀ j : Fin 8, statistic (.pair j) law < threshold (.pair j)) ∧
    (∀ j : Fin 4, statistic (.four j) law < threshold (.four j)) := by
  constructor
  · intro j
    rw [statistic, threshold, ordered_info 1 _ (by decide), div_lt_iff₀ log_pos]
    change (2:ℝ) * info false 1 + info true 2 < _
    linarith [boundP1.2, boundT2.2, log_two_bounds.1]
  · intro j
    rw [statistic, threshold, ordered_info 2 _ (by decide), div_lt_iff₀ log_pos]
    change (4:ℝ) * info false 1 + info true 4 < _
    linarith [boundP1.2, boundT4.2, log_two_bounds.1]

theorem block_rates (b : Nodes 5) : statistic (.block b) law < threshold (.block b) := by
  obtain ⟨k,j⟩ := b
  rw [statistic, threshold]
  fin_cases k
  · change entropy (summed 0 j.val) law < 38604/100000
    rw [summed_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 1 + info true 1 < _
    linarith [boundP1.2, boundT1.2, log_two_bounds.1]
  · change entropy (summed 1 j.val) law < 62950/100000
    rw [summed_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 2 + info true 2 < _
    linarith [boundP2.2, boundT2.2, log_two_bounds.1]
  · change entropy (summed 2 j.val) law < 96220/100000
    rw [summed_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 4 + info true 4 < _
    linarith [boundP4.2, boundT4.2, log_two_bounds.1]
  · change entropy (summed 3 j.val) law < 133115/100000
    rw [summed_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 8 + info true 8 < _
    linarith [boundP8.2, boundT8.2, log_two_bounds.1]
  · change entropy (summed 4 j.val) law < 150001/100000
    have hj : j.val = 0 := by have : j.val < 1 := j.isLt; omega
    rw [hj, root_entropy]
    norm_num

theorem child_rates (b : Nodes 4) : statistic (.child b) law < threshold (.child b) := by
  obtain ⟨k,j⟩ := b
  rw [statistic, threshold]
  fin_cases k
  · change conditionalEntropy (summed 0 j.val) (summed (0+1) (j.val/2)) law < 14182/100000
    rw [child_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 1 + info false 1 - info false 2 < _
    linarith [boundP1.2, boundP2.1, log_two_bounds.1]
  · change conditionalEntropy (summed 1 j.val) (summed (1+1) (j.val/2)) law < 29348/100000
    rw [child_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 2 + info false 2 - info false 4 < _
    linarith [boundP2.2, boundP4.1, log_two_bounds.1]
  · change conditionalEntropy (summed 2 j.val) (summed (2+1) (j.val/2)) law < 57686/100000
    rw [child_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 4 + info false 4 - info false 8 < _
    linarith [boundP4.2, boundP8.1, log_two_bounds.1]
  · change conditionalEntropy (summed 3 j.val) (summed (3+1) (j.val/2)) law < 101850/100000
    rw [child_info _ _ (by decide), div_lt_iff₀ log_pos]
    change info false 8 + info false 8 - info false 16 < _
    linarith [boundP8.2, boundP16.1, log_two_bounds.1]

theorem given_rates (j : Fin 16) : statistic (.given j) law < threshold (.given j) := by
  rw [statistic, threshold, given_info, div_lt_iff₀ log_pos]
  linarith [boundP1.2, boundP15.2, boundP16.1, log_two_bounds.1]

theorem rates : Rates := by
  refine ⟨row_strict, ?_⟩
  intro t
  cases t with
  | pair j => exact ordered_rates.1 j
  | four j => exact ordered_rates.2 j
  | block b => exact block_rates b
  | child b => exact child_rates b
  | given j => exact given_rates j
  | likelihood => exact likelihood_rate

set_option pp.fullNames true
#print axioms ordered_rates
#print axioms block_rates
#print axioms child_rates
#print axioms given_rates
#print axioms rates

end
end PESS.ClassicalBridge.Matrices.Typical
