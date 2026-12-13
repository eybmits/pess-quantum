import RowLaw

/-!
The per-column information and root entropy of the sixteen-row law.
The logarithmic inequalities are proved by rational series enclosures.
-/

namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem log_two_bounds : 0.693147180 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147181 := by
  have h := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) 10
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_zero_digit : Real.log (927 / 1000) ≤ -0.07580171 := by
  have h := Real.sum_range_sub_log_div_le (x := -73/1927) (by norm_num) 4
  norm_num [Finset.sum_range_succ, abs_le] at h
  linarith

private theorem log_sign_digit : Real.log (73 / 2000) ≤ -3.31044301 := by
  have h := Real.sum_range_sub_log_div_le (x := 21/271) (by norm_num) 4
  have he : Real.log (146/125) = Real.log (73/2000) + (5:ℝ) * Real.log 2 := by
    rw [show (146:ℝ)/125 = 73/2000 * 2^5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  norm_num [Finset.sum_range_succ, abs_le] at h
  linarith [log_two_bounds.1]

private theorem log_bias_zero : Real.log (ternary 0 / fibre total base 0) ≤ 0.18397275 := by
  have h := Real.sum_range_sub_log_div_le
    (x := 201983063 / 2201983063) (by norm_num) 4
  norm_num [Finset.sum_range_succ, abs_le] at h
  have h0 : 0 < ternary 0 / fibre total base 0 :=
    div_pos (by norm_num [ternary]) (base_fibre _ (by norm_num [ternary]))
  apply (Real.log_le_log h0 (show ternary 0 / fibre total base 0 ≤
      1201983063 / 1000000000 from ?_)).trans
  · linarith
  · have hc : coeff 73 1854 16 0 = 27261615427658998596608606306866042817325106002878790 := by decide +kernel
    rw [base_total_weight 0 (by decide)]
    norm_num [hc, ternary]

private theorem log_bias_sign (d : ℤ) (hd : d = 1 ∨ d = -1) :
    Real.log (ternary d / fibre total base d) ≤ 0.13205988 := by
  have h := Real.sum_range_sub_log_div_le
    (x := 141176639 / 2141176639) (by norm_num) 4
  norm_num [Finset.sum_range_succ, abs_le] at h
  have ht : ternary d = 1 / 4 := by rcases hd with rfl | rfl <;> norm_num [ternary]
  have h0 : 0 < ternary d / fibre total base d :=
    div_pos (by rw [ht]; norm_num) (base_fibre _ (by rw [ht]; norm_num))
  apply (Real.log_le_log h0 (show ternary d / fibre total base d ≤
      1141176639 / 1000000000 from ?_)).trans
  · linarith
  · have hc : coeff 73 1854 16 1 = 14357111289005903274283697408974779568066636680274080 := by decide +kernel
    have ha : d.natAbs = 1 := by omega
    rw [base_total_weight d ha.le, ht, ha, hc]
    norm_num

/-- Any statistic of the total has the three-point law. -/
theorem expectation_total (f : ℤ → ℝ) :
    average (fun c => f (total c)) law = 1/2 * f 0 + 1/4 * f 1 + 1/4 * f (-1) := by
  have hf (d : ℤ) : fibre total law d = ternary d := mixture_fibre total base base_fibre d
  calc
    _ = fibre total law 0 * f 0 + fibre total law 1 * f 1 +
        fibre total law (-1) * f (-1) := by
      unfold average fibre
      rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases h : total c = 0
      · simp [h]
      by_cases h' : total c = 1
      · simp [h']
      by_cases h'' : total c = -1
      · simp [h'']
      simp [law, mixture, ternary, h, h', h'']
    _ = _ := by rw [hf,hf,hf]; norm_num [ternary]

theorem mean_log_digit (j : Fin 16) :
    average (fun c : Column => Real.log (if (c j).val = 0 then 927 / 1000 else 73 / 2000)) law ≤
      -0.07580171 + (-3.31044301 + 0.07580171) * 0.059716035 := by
  have h : (0.059716035 : ℝ) ≤ average (occupied j) law := by
    rw [row_mean]
    apply (le_div_iff₀ (Nat.cast_pos.mpr row_cap.1)).mpr
    have hc : (59716035 : ℝ) * denominator < (1000000000 : ℝ) * numerator := by
      exact_mod_cast row_cap.2.1
    linarith
  calc
    _ ≤ ∑ c, law c * (-0.07580171 + (-3.31044301 + 0.07580171) * occupied j c) := by
      apply sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (law_nonneg c)
      have hr : row c j = c j :=
        congrArg c (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      unfold occupied
      rw [hr]
      by_cases hx : (c j).val = 0
      · simpa [hx, digit_ne_one] using log_zero_digit
      · simp only [digit_ne_one, ite_eq_right hx, ite_eq_left (show (c j).val ≠ 0 from hx)]
        linarith [log_sign_digit]
    _ = -0.07580171 + (-3.31044301 + 0.07580171) * average (occupied j) law := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, law_total, average, mul_sum]
      rw [one_mul]
      congr 1
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := by linarith

theorem likelihood_rate : statistic .likelihood law < threshold .likelihood := by
  let f (d : ℤ) := Real.log (ternary d / fibre total base d)
  let g (j : Fin 16) (c : Column) :=
    Real.log (if (c j).val = 0 then 927 / 1000 else 73 / 2000)
  have he : statistic .likelihood law =
      (∑ j, average (g j) law) + average (fun c => f (total c)) law := by
    rw [statistic]
    unfold average
    rw [sum_comm (s := (univ : Finset (Fin 16))) (t := (univ : Finset Column)),
      ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    by_cases h : law c = 0
    · simp [h]
    have hb : ternary (total c) / fibre total base (total c) ≠ 0 := by
      intro hz
      exact h (by rw [law, mixture, hz, mul_zero])
    have hn (i : Fin 16) : (if (c i).val = 0 then (927:ℝ) / 1000 else 73 / 2000) ≠ 0 := by
      split <;> norm_num
    have hg : Real.log (base c) = ∑ j, g j c := Real.log_prod (fun j _ => hn j)
    rw [← mul_sum, ← mul_add, ← hg]
    congr 1
    exact Real.log_mul (base_pos c).ne' hb
  have hs : (∑ j, average (g j) law) ≤ (16 : ℝ) *
      (-0.07580171 + (-3.31044301 + 0.07580171) * 0.059716035) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using sum_le_sum (s := univ) (fun j _ => mean_log_digit j)
  rw [he, expectation_total, threshold]
  unfold f
  linarith [log_bias_zero, log_bias_sign 1 (Or.inl rfl), log_bias_sign (-1) (Or.inr rfl),
    log_two_bounds.2]

/-- Rewrite any marginal entropy as an expectation over the original alphabet. -/
theorem entropy_expected {B : Type} [Fintype B] [DecidableEq B] (g : Column → B) :
    entropy g law = -average (fun c => Real.log (marginal g law (g c))) law / Real.log 2 := by
  unfold entropy
  congr 1
  simp only [Real.negMulLog_eq_neg, sum_neg_distrib]
  congr 1
  unfold marginal average
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp [mul_ite, ite_mul]

theorem root_sum (c : Column) : sumValue 4 0 c = total c := by
  let v : Columns 1 := fun _ => c
  let i : Fin (left 1 + right 1) := ⟨0, by decide⟩
  have h := ClassicalTree.column_sum 4 (encode v) i
  rw [total_root, encode, node_column] at h
  exact h

theorem root_marginal (c : Column) :
    marginal (summed 4 0) law (summed 4 0 c) = ternary (total c) := by
  rw [← mixture_fibre total base base_fibre (total c)]
  unfold marginal average fibre
  apply sum_congr rfl
  intro x _
  have he : summed 4 0 x = summed 4 0 c ↔ total x = total c := by
    rw [← root_sum, ← root_sum c]
    exact Subtype.ext_iff
  simp only [he, mul_ite, mul_one, mul_zero, law]

theorem root_entropy : entropy (summed 4 0) law = 3/2 := by
  rw [entropy_expected]
  simp_rw [root_marginal]
  rw [expectation_total (fun d => Real.log (ternary d))]
  all_goals
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log (1/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h4 : Real.log (1/4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    apply (div_eq_iff hl.ne').mpr
    norm_num [ternary] at *
    linarith

set_option pp.fullNames true
#print axioms likelihood_rate
#print axioms root_entropy

end
end PESS.ClassicalBridge.Matrices.Typical
