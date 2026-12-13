import MarginalLaw

/-! Block and conditional entropy identities for the actual sixteen-row law.

The probability of a pair of adjacent sums factors as the product of their
two unconditioned weights times a suffix factor depending only on the parent
sum. The suffix factor therefore cancels in the conditional information.
The calculations below take logarithms only on the support of the law. -/
namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical ColumnRates
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem log_factor {B : Type} [Fintype B] [DecidableEq B] (g : Column → B)
    (a b : Column → ℝ) (h : ∀ c, marginal g law (g c) = a c * b c) :
    entropy g law = (-average (fun c => Real.log (a c)) law +
      -average (fun c => Real.log (b c)) law) / Real.log 2 := by
  rw [entropy_expected, ← neg_add]
  congr 2
  unfold average
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases hc : law c = 0
  · simp [hc]
  have hm : 0 < marginal g law (g c) := by
    refine lt_of_lt_of_le ((law_nonneg c).lt_of_ne (Ne.symm hc)) ?_
    have he := single_le_sum (s := univ)
      (f := fun x => law x * (if g x = g c then (1:ℝ) else 0))
      (fun x _ => mul_nonneg (law_nonneg x) (by split <;> norm_num)) (mem_univ c)
    simpa only [marginal, average, ite_true, mul_one] using he
  rw [h] at hm
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hm.ne'
  dsimp only
  rw [h, Real.log_mul ha hb, mul_add]

theorem info_average (t : Bool) {n : ℕ} (hn : n ≤ 16) (o : ℕ) :
    -average (fun c => Real.log (factor t n (totalAt (window n o c)))) law = info t n := by
  exact congrArg Neg.neg (sum_average hn o (fun d => Real.log (factor t n d)))

theorem sum_info {B : Type} [Fintype B] [DecidableEq B] (g : Column → B)
    {n : ℕ} (hn : n ≤ 16) (o : ℕ)
    (hg : ∀ x y, g y = g x ↔ totalAt (window n o y) = totalAt (window n o x)) :
    entropy g law = (info false n + info true n) / Real.log 2 := by
  rw [← info_average false hn o, ← info_average true hn o]
  exact log_factor g (fun c => independent n (totalAt (window n o c)))
    (fun c => tail n (totalAt (window n o c))) (fun c => sum_at g hn o c (hg c))

theorem summed_info (k j : ℕ) (hk : 2^k ≤ 16) :
    entropy (summed k j) law = (info false (2^k) + info true (2^k)) / Real.log 2 := by
  apply sum_info (summed k j) hk (j*2^k)
  intro x y
  rw [← window_sum, ← window_sum]
  exact Subtype.ext_iff

theorem conditional_info {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (g : Column → B) (h : Column → C)
    {n m : ℕ} (hn : n+m ≤ 16) (o : ℕ)
    (hg : ∀ x y, (h y, g y) = (h x, g x) ↔
      totalAt (window n o y) = totalAt (window n o x) ∧
      totalAt (window m (o+n) y) = totalAt (window m (o+n) x))
    (hh : ∀ x y, h y = h x ↔ totalAt (window (n+m) o y) = totalAt (window (n+m) o x)) :
    conditionalEntropy g h law =
      (info false n + info false m - info false (n+m)) / Real.log 2 := by
  let a (c : Column) := independent n (totalAt (window n o c))
  let b (c : Column) := independent m (totalAt (window m (o+n) c))
  let t (c : Column) := tail (n+m) (totalAt (window (n+m) o c))
  let pair (c : Column) := (h c, g c)
  have he (c : Column) : marginal pair law (pair c) = a c * b c * t c := by
    rw [double_at pair hn o c (hg c)]
    unfold t
    rw [append_window, append_total]
  have ha : -average (fun c => Real.log (a c * b c)) law =
      info false n + info false m := by
    rw [← info_average false (show n ≤ 16 by omega) o,
      ← info_average false (show m ≤ 16 by omega) (o+n), ← neg_add]
    unfold average
    rw [← sum_add_distrib]
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro c _
    by_cases hc : law c = 0
    · simp [hc]
    have hm : 0 < marginal pair law (pair c) := by
      refine lt_of_lt_of_le ((law_nonneg c).lt_of_ne (Ne.symm hc)) ?_
      have hs := single_le_sum (s := univ)
        (f := fun x => law x * (if pair x = pair c then (1:ℝ) else 0))
        (fun x _ => mul_nonneg (law_nonneg x) (by split <;> norm_num)) (mem_univ c)
      simpa only [marginal, average, ite_true, mul_one] using hs
    rw [he] at hm
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hm.ne').1
    dsimp only
    rw [Real.log_mul ha hb, mul_add]
    rfl
  have ht : -average (fun c => Real.log (t c)) law = info true (n+m) :=
    info_average true hn o
  rw [conditionalEntropy, sum_info h hn o hh,
    log_factor pair (fun c => a c * b c) t he, ha, ht]
  ring

set_option pp.fullNames true
#print axioms summed_info
#print axioms conditional_info

end
end PESS.ClassicalBridge.Matrices.Typical
