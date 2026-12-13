import JointInformation

/-! Ordered words retain the individual digit weights in the product law. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem digit_weight (x : Vec 1) :
    independent 1 (totalAt x) = tritWeight (x 0).val := by
  have he (y : Vec 1) : totalAt y = totalAt x ↔ y = x := by
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact Subtype.ext (by simpa [totalAt] using h)
    · rintro rfl
      rfl
  simp [independent, fibre, he, baseAt]

theorem mean_log_base (n o : ℕ) :
    -average (fun c => Real.log (baseAt (window n o c))) law = (n:ℝ) * info false 1 := by
  have hm (i : Fin n) : -average (fun c =>
      Real.log (tritWeight (window n o c i).val)) law = info false 1 := by
    rw [← info_average false (show 1 ≤ 16 by decide) (o+i.val)]
    simp only [factor, Bool.false_eq_true, ite_false, digit_weight]
    simp only [window, Fin.val_zero, add_zero]
  have hw (c : Column) : Real.log (baseAt (window n o c)) =
      ∑ i, Real.log (tritWeight (window n o c i).val) := by
    apply Real.log_prod
    intro i _
    unfold tritWeight
    split <;> norm_num
  simp_rw [hw]
  calc
    _ = ∑ i : Fin n, -average (fun c => Real.log (tritWeight (window n o c i).val)) law := by
      unfold average
      simp only [mul_sum,sum_neg_distrib]
      rw [sum_comm]
    _ = _ := by simp [hm]

private theorem symbol_size (k j : ℕ) (c : Column) : (symbol k j c).length = 2^k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [symbol, List.length_append, ih, ih, pow_succ, Nat.mul_two]

private theorem symbol_window (k j : ℕ) (x y : Column) :
    symbol k j y = symbol k j x ↔ window (2^k) (j*2^k) y = window (2^k) (j*2^k) x := by
  induction k generalizing j with
  | zero =>
    simp only [symbol, List.cons.injEq, and_true, pow_zero, mul_one]
    constructor
    · intro he
      funext i
      have hi : i = 0 := by apply Fin.ext; have h : i.val < 1 := i.isLt; omega
      rw [hi]
      apply Subtype.ext
      simpa [window] using congrArg ClassicalTree.sign he
    · intro he
      simpa [window] using congrArg digit (congrFun he 0)
  | succ k ih =>
    rw [symbol, symbol, pow_succ, Nat.mul_two, append_window, append_window _ _ _ x]
    rw [show j*(2^k+2^k) = 2*j*2^k by ring,
      show 2*j*2^k+2^k = (2*j+1)*2^k by ring]
    constructor
    · intro he
      obtain ⟨hl,hr⟩ := List.append_inj he
        ((symbol_size _ _ _).trans (symbol_size _ _ _).symm)
      rw [(ih _).mp hl, (ih _).mp hr]
    · intro he
      have hl := funext (fun i : Fin (2^k) => congrFun he (i.castAdd (2^k)))
      have hr := funext (fun i : Fin (2^k) => congrFun he (i.natAdd (2^k)))
      simp only [Fin.append_left] at hl
      simp only [Fin.append_right] at hr
      rw [(ih _).mpr hl, (ih _).mpr hr]

theorem ordered_info (k j : ℕ) (hk : 2^k ≤ 16) :
    entropy (ordered k j) law =
      (((2^k:ℕ):ℝ) * info false 1 + info true (2^k)) / Real.log 2 := by
  rw [← mean_log_base _ (j*2^k), ← info_average true hk (j*2^k)]
  apply log_factor
  intro c
  apply ordered_at (ordered k j) hk (j*2^k) c
  intro y
  exact Subtype.ext_iff.trans (symbol_window k j c y)

set_option pp.fullNames true
#print axioms mean_log_base
#print axioms ordered_info

end
end PESS.ClassicalBridge.Matrices.Typical
