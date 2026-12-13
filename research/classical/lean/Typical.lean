import Encoding
import Concentration
import Mathlib.Tactic.DeriveFintype

/-!
The actual sixteen-row column mixture, empirical rejection tests and
their exponential bound. The numerical estimates on the population
statistics are recorded separately from this finite probability proof.
-/

namespace PESS.ClassicalBridge.Matrices.Typical

open ClassicalMass Concentration Encoding Finset Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

def law : Column → ℝ := mixture total base

theorem law_nonneg (c : Column) : 0 ≤ law c := by
  unfold law mixture
  refine mul_nonneg (base_pos _).le (div_nonneg ?_ ?_)
  · unfold ternary
    split_ifs <;> norm_num
  · apply sum_nonneg
    intro x _
    split
    · exact (base_pos x).le
    · exact le_rfl

theorem law_total : ∑ c, law c = 1 := by
  have hf (d : ℤ) : fibre total law d = ternary d := mixture_fibre total base base_fibre d
  calc
    _ = fibre total law 0 + fibre total law 1 + fibre total law (-1) := by
      unfold fibre
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases h : total c = 0
      · simp [h]
      by_cases h' : total c = 1
      · simp [h']
      by_cases h'' : total c = -1
      · simp [h'']
      simp [law, mixture, ternary, h, h', h'']
    _ = _ := by rw [hf, hf, hf]; norm_num [ternary]

/-- The probability of a sixteen-row matrix is the finite product law. -/
theorem prob_total (m : ℕ) : ∑ v : Columns m, prob v = 1 := by
  change ∑ v : Columns m, (∏ i, law (v i)) = 1
  rw [← Fintype.prod_sum (fun _ : Fin m => law)]
  simp [law_total]

section IntegerThreshold

variable {B : Type} [Fintype B] [DecidableEq B]

def count (y : Fin m → B) (b : B) : ℕ := #{i | y i = b}

theorem entropy_formula (hm : 0 < m) (y : Fin m → B) :
    (m : ℝ) * (∑ b, Real.negMulLog (empirical y b)) =
      (m : ℝ) * Real.log m - ∑ b, (count y b : ℝ) * Real.log (count y b) := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hall : ∑ b, (count y b : ℝ) = m := by
    rw [← Nat.cast_sum]
    congr 1
    simpa [count] using sum_card_fiberwise_eq_card_filter univ univ y
  rw [mul_sum]
  calc
    _ = ∑ b, ((count y b : ℝ) * Real.log m - (count y b : ℝ) * Real.log (count y b)) := by
      refine sum_congr rfl ?_
      intro b _
      rw [Real.negMulLog_eq_neg, empirical, Fintype.card_fin]
      change (m : ℝ) * -((count y b : ℝ) / m * Real.log ((count y b : ℝ) / m)) = _
      by_cases hb : count y b = 0
      · simp [hb]
      rw [Real.log_div (by exact_mod_cast hb) hpos.ne', mul_neg, ← mul_assoc,
        mul_div_cancel₀ _ hpos.ne']
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, hall]

private theorem counts_bound (hm : 0 < m) (y : Fin m → B) (u : ℕ)
    (hy : (∑ b, Real.negMulLog (empirical y b)) / Real.log 2 ≤ u / 100000) :
    m ^ (100000 * m) ≤ 2 ^ (u * m) * ∏ b, count y b ^ (100000 * count y b) := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).mp hy) hpos.le
  rw [entropy_formula hm] at he
  have hp (b : B) : (0 : ℝ) < (count y b : ℝ) ^ (100000 * count y b) := by
    by_cases h : count y b = 0
    · simp [h]
    exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _
  have hq : (0 : ℝ) < ∏ b, (count y b : ℝ) ^ (100000 * count y b) :=
    prod_pos (fun b _ => hp b)
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
  apply (Real.log_le_log_iff (pow_pos hpos _) (mul_pos (pow_pos (by norm_num) _) hq)).mp
  rw [Real.log_mul (by positivity) hq.ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun b _ => (hp b).ne')]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  rw [← mul_sum]
  linarith

/-- The integer comparison used in the tree follows from the test in bits.
It is enough to sum over the image, since absent symbols contribute 0^0 = 1. -/
private theorem passes_of_empirical (hm : 0 < m) (y : Fin m → B)
    (g : B → List (Fin 3)) (hg : Function.Injective g) (u : ℕ)
    (hy : (∑ b, Real.negMulLog (empirical y b)) / Real.log 2 ≤ u / 100000) :
    ClassicalTree.entropy (g ∘ y) u := by
  let c (z : List (Fin 3)) := #{i | g (y i) = z}
  have cg (b : B) : c (g b) = count y b := by simp [c, count, hg.eq_iff]
  have hi : univ.image (g ∘ y) = (univ.image y).image g := by rw [image_image]
  change m ^ (100000 * m) ≤ 2 ^ (u * m) * ∏ z ∈ univ.image (g ∘ y), c z ^ (100000 * c z)
  rw [hi, prod_image hg.injOn]
  simp only [cg]
  have hprod : ∏ b ∈ univ.image y, count y b ^ (100000 * count y b) =
      ∏ b, count y b ^ (100000 * count y b) := by
    refine prod_subset (subset_univ _) ?_
    intro b _ hb
    have hc : count y b = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun i hi' => hb
        (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi').2⟩)
    simp [hc]
  rw [hprod]
  exact counts_bound hm y u hy

end IntegerThreshold

/-- Statistics are computed on the same ordered columns as in the tree. -/
def sumValue (k j : ℕ) (c : Column) := ((symbol k j c).map ClassicalTree.sign).sum

def ordered (k j : ℕ) := Set.rangeFactorization (symbol k j)
def summed (k j : ℕ) := Set.rangeFactorization (sumValue k j)

/-- Nodes at levels 0 through n-1. -/
abbrev Nodes (n : ℕ) := Σ k : Fin n, Fin (16 / 2 ^ k.val)

inductive Test
  | pair (j : Fin 8)
  | four (j : Fin 4)
  | block (b : Nodes 5)
  | child (b : Nodes 4)
  | given (j : Fin 16)
  | likelihood
  deriving Fintype

def statistic : Test → (Column → ℝ) → ℝ
  | .pair j => entropy (ordered 1 j)
  | .four j => entropy (ordered 2 j)
  | .block ⟨k,j⟩ => entropy (summed k j)
  | .child ⟨k,j⟩ => conditionalEntropy (summed k j) (summed (k.val + 1) (j.val / 2))
  | .given j => conditionalEntropy (summed 0 j) (summed 4 0)
  | .likelihood => average (fun c => Real.log (law c))

def threshold : Test → ℝ
  | .pair _ => 77131 / 100000
  | .four _ => 153929 / 100000
  | .block ⟨k,_⟩ => (![38604,62950,96220,133115,150001] k : ℝ) / 100000
  | .child ⟨k,_⟩ => (![14182,29348,57686,101850] k : ℝ) / 100000
  | .given _ => 36027 / 100000
  | .likelihood => -(598050 / 100000) * Real.log 2

theorem statistic_continuous (t : Test) : Continuous (statistic t) := by
  cases t with
  | pair j => exact continuous_entropy _
  | four j => exact continuous_entropy _
  | block b => cases b; exact continuous_entropy _
  | child b => cases b; exact continuous_conditionalEntropy _ _
  | given j => exact continuous_conditionalEntropy _ _
  | likelihood => exact continuous_average _

def occupied (j : Fin 16) (c : Column) : ℝ :=
  if digit (row c j) ≠ 1 then 1 else 0

def z : ℝ := 59717 / 1000000

/-- Population inequalities on the specified mixture. These are the
numerical inputs, independent of the number of columns and of the box. -/
def Rates : Prop :=
  (∀ j, average (occupied j) law < z) ∧ (∀ t, statistic t law < threshold t)

def support {l : ℕ} (e : Fin l ↪ Fin m) (v : Columns m) : Prop :=
  ∀ j : Fin 16, ClassicalTree.sparse (fun i => digit (row (v (e i)) j))

def empiricalTests (v : Columns m) : Prop :=
  ∀ t, statistic t (empirical v) < threshold t

def typical (v : Columns m) : Prop :=
  support (leftEmb m) v ∧ support (rightEmb m) v ∧ empiricalTests v

/-- Applying the empirical law to a list-valued statistic agrees with
the tree's observed-list test. -/
theorem list_test (hm : 0 < m) (v : Columns m) (k j u : ℕ)
    (h : entropy (ordered k j) (empirical v) ≤ (u : ℝ) / 100000) :
    ClassicalTree.entropy (fun i => symbol k j (v i)) u := by
  unfold entropy at h
  rw [empirical_marginal] at h
  exact passes_of_empirical hm (ordered k j ∘ v) Subtype.val
    (fun _ _ he => Subtype.ext he) u h

/-- The probability cap is in bits per column, including zero-mass matrices. -/
theorem typical_probability (hm : 0 < m) (v : Columns m) (hv : typical v) :
    prob v ≤ (2 : ℝ) ^ (-(598050 / 100000 : ℝ) * m) := by
  by_cases hp : prob v = 0
  · rw [hp]
    positivity
  have hx : ∀ i, law (v i) ≠ 0 := by
    intro i hi
    apply hp
    change (∏ j, law (v j)) = 0
    exact prod_eq_zero (mem_univ i) hi
  have h := hv.2.2 .likelihood
  rw [statistic, threshold, empirical_log_mass law v hx, Fintype.card_fin] at h
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprob := lt_of_le_of_ne (prob_nonneg v) (Ne.symm hp)
  apply (Real.log_le_log_iff hprob (by positivity)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  change Real.log (mass law v) ≤ _
  exact ((div_lt_iff₀ hpos).mp h).le.trans (by apply le_of_eq; ring)

theorem typical_shape (hm : 2 ≤ m) (v : Columns m) (hv : typical v) :
    ClassicalTree.shape 4 (encode v) := by
  apply shape_of_tests v
  · intro j hj
    exact hv.1 ⟨j,hj⟩
  · intro j hj
    exact hv.2.1 ⟨j,hj⟩
  · intro j hj
    apply list_test (by omega)
    simpa only [statistic, threshold, Nat.cast_ofNat] using (hv.2.2 (.pair ⟨j,hj⟩)).le
  · intro j hj
    apply list_test (by omega)
    simpa only [statistic, threshold, Nat.cast_ofNat] using (hv.2.2 (.four ⟨j,hj⟩)).le

/-- A failed half-row cap violates the corresponding empirical frequency bound. -/
private theorem missed_sparse {l : ℕ} (e : Fin l ↪ Fin m) (v : Columns m)
    (j : Fin 16) (h : ¬ ClassicalTree.sparse (fun i => digit (row (v (e i)) j))) :
    ((univ.map e).card : ℝ) * z ≤ ∑ i ∈ univ.map e, occupied j (v i) := by
  unfold ClassicalTree.sparse at h
  let s := univ.filter (fun i => digit (row (v (e i)) j) ≠ 1)
  have hc : 59717 * l ≤ 1000000 * s.card := by
    change ¬s.card ≤ _ at h
    omega
  rw [card_map, card_univ, Fintype.card_fin, sum_map]
  unfold occupied z
  rw [sum_boole]
  change (l : ℝ) * (59717 / 1000000) ≤ s.card
  have hc' : (59717 : ℝ) * l ≤ 1000000 * s.card := by exact_mod_cast hc
  linarith

private theorem supports {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hslack : ∀ j, average (occupied j) law + δ ≤ z)
    {l : ℕ} (e : Fin l ↪ Fin m) (hl : m ≤ 3 * l) :
    ∑ v : Columns m, (if support e v then 0 else prob v) ≤
      16 * Real.exp (-(m : ℝ) * (δ / 3) ^ 2 / 4) := by
  let F : Fin 16 → Finset (Fin m) := fun _ => univ.map e
  have hF (j : Fin 16) : (Fintype.card (Fin m) : ℝ) ≤ 3 * (F j).card := by
    rw [Fintype.card_fin, show F j = univ.map e from rfl, card_map, card_univ, Fintype.card_fin]
    exact_mod_cast hl
  have hw (j : Fin 16) (a : Column) : 0 ≤ occupied j a ∧ occupied j a ≤ 1 := by
    unfold occupied
    split <;> norm_num
  let S := univ.filter (fun v => ¬support e v)
  have hb : ∀ v ∈ S, ∃ j, (F j).card * z ≤ ∑ i ∈ F j, occupied j (v i) := by
    intro v hv
    have h := (mem_filter.mp hv).2
    unfold support at h
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact ⟨j, missed_sparse e v j hj⟩
  have hh := masked_support law_nonneg law_total S F hF occupied hw z δ hd hd' hslack hb
  rw [show S = univ.filter (fun v => ¬support e v) from rfl, sum_filter,
    Fintype.card_fin, Fintype.card_fin] at hh
  simpa only [ite_not, Nat.cast_ofNat, mass, law, prob] using hh

private theorem empirical_loss (h : ∀ t, statistic t law < threshold t) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m →
      ∑ v : Columns m, (if empiricalTests v then 0 else prob v) ≤
        (Fintype.card Column : ℝ) * 2 * Real.exp (-(m : ℝ) * c) := by
  obtain ⟨c, hc, hbound⟩ := continuous_tests law_nonneg law_total statistic threshold
    (fun t => (statistic_continuous t).continuousAt) h
  refine ⟨c, hc, ?_⟩
  intro m hm
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let S := univ.filter (fun v : Columns m => ¬empiricalTests v)
  have hb : ∀ v ∈ S, ∃ t, threshold t ≤ statistic t (empirical v) := by
    intro v hv
    have hbad := (mem_filter.mp hv).2
    unfold empiricalTests at hbad
    obtain ⟨t, ht⟩ := not_forall.mp hbad
    exact ⟨t, not_lt.mp ht⟩
  have hh := hbound S hb
  rw [show S = univ.filter (fun v : Columns m => ¬empiricalTests v) from rfl, sum_filter,
    Fintype.card_fin] at hh
  simpa only [ite_not, mass, law, prob] using hh

private theorem bad_union (m : ℕ) :
    ∑ v : Columns m, (if typical v then 0 else prob v) ≤
    (∑ v : Columns m, if support (leftEmb m) v then 0 else prob v) +
    (∑ v : Columns m, if support (rightEmb m) v then 0 else prob v) +
    (∑ v : Columns m, if empiricalTests v then 0 else prob v) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hp := prob_nonneg v
  unfold typical
  split_ifs <;> first | linarith | tauto

/-- The probability of a rejected sixteen-row matrix is exponentially small,
with constants independent of matrix length, labels and input weights. -/
theorem atypical_mass (h : Rates) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 2 ≤ m →
      ∑ v : Columns m, (if typical v then 0 else prob v) ≤
        C * Real.exp (-(m : ℝ) * c) := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => average (occupied j) law) univ_nonempty
  let δ := min (z - average (occupied j) law) 1
  have hd : 0 < δ := lt_min (sub_pos.mpr (h.1 j)) zero_lt_one
  have hd' : δ ≤ 1 := min_le_right _ _
  have hslack (i : Fin 16) : average (occupied i) law + δ ≤ z := by
    have h1 := hj i (mem_univ i)
    have h2 : δ ≤ z - average (occupied j) law := min_le_left _ _
    linarith
  obtain ⟨r, hr, he⟩ := empirical_loss h.2
  let c := min ((δ / 3) ^ 2 / 4) r
  refine ⟨32 + (Fintype.card Column : ℝ) * 2, c, by positivity, lt_min (by positivity) hr, ?_⟩
  intro m hm
  have hl := supports hd hd' hslack (leftEmb m) (by unfold left; omega)
  have hu := supports hd hd' hslack (rightEmb m) (by unfold right; omega)
  have ee : ∀ t, c ≤ t → Real.exp (-(m : ℝ) * t) ≤ Real.exp (-(m : ℝ) * c) :=
    fun _ ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by simp))
  have hs : Real.exp (-(m : ℝ) * (δ / 3) ^ 2 / 4) ≤ Real.exp (-(m : ℝ) * c) := by
    rw [mul_div_assoc]
    exact ee _ (min_le_left _ _)
  have hi := mul_le_mul_of_nonneg_left (ee r (min_le_right _ _))
    (show 0 ≤ (Fintype.card Column : ℝ) * 2 by positivity)
  have hh := (bad_union m).trans (add_le_add (add_le_add hl hu) (he m hm))
  exact hh.trans (by linarith)

set_option pp.fullNames true
#print axioms law_total
#print axioms prob_total
#print axioms typical_shape
#print axioms typical_probability
#print axioms atypical_mass

end
end PESS.ClassicalBridge.Matrices.Typical
