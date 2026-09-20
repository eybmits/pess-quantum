import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Finite joint isolation and bin-size control

This module formalizes the finite double-counting step in the revised
sparse-bin lemma. For every selected value, at most one quarter of the
outcomes may fail isolation and at most one quarter may fail size control.
The conclusion is that at least one third of the outcomes have at least
one quarter of the selected values satisfying both requirements. All counts
are actual cardinalities of finite filters. No independence is assumed.

The final composition derives the marginal bad-event bounds from pairwise
residue-collision counts and per-value total bin-size estimates, using finite
union and Markov bounds. Those two mathematical estimates remain explicit
hypotheses. This module does not derive them for actual random primes,
construct the modular counting oracle, or formalize quantum amplitude
amplification or runtime. Isolation is also connected to distinct bin images.
-/

namespace PESS.SparseBinControl

/-- A bounded finite random variable whose mean is at least half its upper
bound exceeds one quarter of that bound with probability at least one third.
The distribution is an explicit finite weighted sum, with no independence
premise and no assumed tail inequality. Nonnegativity of the random variable
is not needed for this implication. -/
theorem bounded_mean_tail_one_third {Ω : Type*} (outcomes : Finset Ω)
    (q X : Ω → ℝ) (M : ℝ) (hM : 0 < M)
    (hq : ∀ o ∈ outcomes, 0 ≤ q o)
    (hTotal : (∑ o ∈ outcomes, q o) = 1)
    (hUpper : ∀ o ∈ outcomes, X o ≤ M)
    (hMean : M ≤ 2 * ∑ o ∈ outcomes, q o * X o) :
    1 ≤ 3 * (∑ o ∈ outcomes,
      q o * (if M ≤ 4 * X o then 1 else 0)) := by
  classical
  have hpoint : ∀ o ∈ outcomes,
      4 * X o ≤ M + 3 * M * (if M ≤ 4 * X o then 1 else 0) := by
    intro o ho
    have hbound := hUpper o ho
    by_cases hg : M ≤ 4 * X o
    · simp only [if_pos hg, mul_one]
      linarith
    · simp only [if_neg hg, mul_zero, add_zero]
      linarith
  have hsum := Finset.sum_le_sum (fun o ho =>
    mul_le_mul_of_nonneg_left (hpoint o ho) (hq o ho))
  have hsum' :
      (∑ o ∈ outcomes, 4 * (q o * X o)) ≤
        ∑ o ∈ outcomes, (M * q o + 3 * M *
          (q o * (if M ≤ 4 * X o then 1 else 0))) := by
    convert hsum using 1 <;> apply Finset.sum_congr rfl <;> intro o ho <;> ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hTotal, mul_one] at hsum'
  have hcancel : M * 1 ≤ M * (3 * (∑ o ∈ outcomes,
      q o * (if M ≤ 4 * X o then 1 else 0))) := by
    nlinarith
  exact (mul_le_mul_left hM).mp hcancel

/-- Cardinality of the outcomes satisfying a predicate. -/
noncomputable def countWhere {α : Type*} (s : Finset α) (p : α → Prop) : ℕ := by
  classical
  exact (s.filter p).card

/-- Number of selected values satisfying both isolation and size control. -/
noncomputable def goodValueCount {Ω ι : Type*} (values : Finset ι)
    (badIsolation badSize : Ω → ι → Prop) (o : Ω) : ℕ :=
  countWhere values (fun v => ¬ badIsolation o v ∧ ¬ badSize o v)

/-- The count is a genuine finite indicator sum. -/
theorem countWhere_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    countWhere s p = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := by
  classical
  rw [Finset.sum_boole]
  unfold countWhere
  congr 1
  ext x
  simp only [Finset.mem_filter]

/-- The finite count never exceeds the size of its domain. -/
theorem countWhere_le_card {α : Type*} (s : Finset α) (p : α → Prop) :
    countWhere s p ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

/-- Counting incidences by either coordinate gives the same total. -/
theorem double_count {Ω ι : Type*} (outcomes : Finset Ω) (values : Finset ι)
    (good : Ω → ι → Prop) :
    (∑ v ∈ values, countWhere outcomes (fun o => good o v)) =
      ∑ o ∈ outcomes, countWhere values (fun v => good o v) := by
  classical
  simp_rw [countWhere_eq_sum]
  exact Finset.sum_comm

/-- Finite Markov inequality at factor four. A nonnegative bin-size function
with total mass at most `beta` times the number of outcomes exceeds
`4 * beta` on at most one quarter of the outcomes. -/
theorem quarter_bad_count_of_bin_mass {Ω : Type*} (outcomes : Finset Ω)
    (binSize : Ω → ℝ) (beta : ℝ) (hBeta : 0 < beta)
    (hNonneg : ∀ o ∈ outcomes, 0 ≤ binSize o)
    (hMass : (∑ o ∈ outcomes, binSize o) ≤ beta * outcomes.card) :
    4 * countWhere outcomes (fun o => 4 * beta < binSize o) ≤ outcomes.card := by
  classical
  have hpoint : ∀ o ∈ outcomes,
      4 * beta * (if 4 * beta < binSize o then (1 : ℝ) else 0) ≤ binSize o := by
    intro o ho
    by_cases hb : 4 * beta < binSize o
    · simp only [if_pos hb, mul_one]
      exact le_of_lt hb
    · simp only [if_neg hb, mul_zero]
      exact hNonneg o ho
  have hsum := Finset.sum_le_sum hpoint
  have hsum' : 4 * beta *
      (countWhere outcomes (fun o => 4 * beta < binSize o) : ℝ) ≤
        ∑ o ∈ outcomes, binSize o := by
    simpa only [← Finset.mul_sum, Finset.sum_boole, countWhere] using hsum
  have hscaled : beta *
      (4 * (countWhere outcomes (fun o => 4 * beta < binSize o) : ℝ)) ≤
        beta * outcomes.card := by
    nlinarith
  have hreal := (mul_le_mul_left hBeta).mp hscaled
  exact_mod_cast hreal

/-- The union bound for a finite family of events, expressed entirely in
actual finite cardinalities. No independence is needed. -/
theorem finite_union_count {Ω ι : Type*} (outcomes : Finset Ω) (events : Finset ι)
    (occurs : Ω → ι → Prop) :
    countWhere outcomes (fun o => ∃ i ∈ events, occurs o i) ≤
      ∑ i ∈ events, countWhere outcomes (fun o => occurs o i) := by
  classical
  have hpoint : ∀ o ∈ outcomes,
      (if ∃ i ∈ events, occurs o i then 1 else 0 : ℕ) ≤
        countWhere events (fun i => occurs o i) := by
    intro o ho
    by_cases hex : ∃ i ∈ events, occurs o i
    · simp only [if_pos hex]
      obtain ⟨i, hi, he⟩ := hex
      apply Finset.card_pos.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
    · simp only [if_neg hex]
      exact Nat.zero_le _
  calc
    _ = ∑ o ∈ outcomes, (if ∃ i ∈ events, occurs o i then 1 else 0 : ℕ) :=
      countWhere_eq_sum _ _
    _ ≤ ∑ o ∈ outcomes, countWhere events (fun i => occurs o i) :=
      Finset.sum_le_sum hpoint
    _ = _ := (double_count outcomes events occurs).symm

/-- Failure of isolation is a union of the pairwise residue-collision events
with the other selected values. -/
theorem isolation_count_le_pair_sum {Ω ι κ : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (values : Finset ι) (residue : Ω → ι → κ) (v : ι) :
    countWhere outcomes (fun o => ∃ u ∈ values,
      u ≠ v ∧ residue o u = residue o v) ≤
      ∑ u ∈ values.erase v, countWhere outcomes (fun o => residue o u = residue o v) := by
  classical
  have hUnion := finite_union_count outcomes (values.erase v)
    (fun o u => residue o u = residue o v)
  simpa only [Finset.mem_erase, and_assoc, and_left_comm, and_comm] using hUnion

/-- A common per-pair collision-count bound gives an explicit isolation bound
with the factor `number of other selected values`, without independence. -/
theorem isolation_count_le_card_mul {Ω ι κ : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (values : Finset ι) (residue : Ω → ι → κ)
    (v : ι) (C : ℕ)
    (hPair : ∀ u ∈ values.erase v,
      countWhere outcomes (fun o => residue o u = residue o v) ≤ C) :
    countWhere outcomes (fun o => ∃ u ∈ values,
      u ≠ v ∧ residue o u = residue o v) ≤ (values.erase v).card * C := by
  have hsum := Finset.sum_le_sum hPair
  have hsum' : (∑ u ∈ values.erase v,
      countWhere outcomes (fun o => residue o u = residue o v)) ≤
        (values.erase v).card * C := by
    simpa using hsum
  exact (isolation_count_le_pair_sum outcomes values residue v).trans hsum'

/-- Two marginal quarter-failure bounds imply a joint half-success bound.
The conclusion concerns an actual intersection, with no independence premise. -/
theorem joint_good_half {Ω : Type*} (outcomes : Finset Ω)
    (badIsolation badSize : Ω → Prop)
    (hIsolation : 4 * countWhere outcomes badIsolation ≤ outcomes.card)
    (hSize : 4 * countWhere outcomes badSize ≤ outcomes.card) :
    outcomes.card ≤ 2 * countWhere outcomes
      (fun o => ¬ badIsolation o ∧ ¬ badSize o) := by
  classical
  have hpoint : ∀ o ∈ outcomes,
      (1 : ℕ) ≤ (if ¬ badIsolation o ∧ ¬ badSize o then 1 else 0) +
        (if badIsolation o then 1 else 0) + (if badSize o then 1 else 0) := by
    intro o ho
    by_cases hi : badIsolation o <;> by_cases hb : badSize o <;> simp [hi, hb]
  have hsum := Finset.sum_le_sum hpoint
  have hcover : outcomes.card ≤
      countWhere outcomes (fun o => ¬ badIsolation o ∧ ¬ badSize o) +
        countWhere outcomes badIsolation + countWhere outcomes badSize := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← countWhere_eq_sum] using hsum
  omega

/-- An incidence count with at least half the maximum total mass has at least
one third of its rows containing at least one quarter of the columns.
The integer event `L ≤ 4*g` expresses `g ≥ L/4` without rounding ambiguity. -/
theorem many_large_rows {Ω : Type*} (outcomes : Finset Ω) (g : Ω → ℕ)
    (L : ℕ) (hL : 0 < L)
    (hUpper : ∀ o ∈ outcomes, g o ≤ L)
    (hMass : L * outcomes.card ≤ 2 * ∑ o ∈ outcomes, g o) :
    outcomes.card ≤ 3 * countWhere outcomes (fun o => L ≤ 4 * g o) := by
  classical
  have hpoint : ∀ o ∈ outcomes,
      4 * g o ≤ L + 3 * L * (if L ≤ 4 * g o then 1 else 0) := by
    intro o ho
    have hoBound := hUpper o ho
    by_cases hg : L ≤ 4 * g o
    · simp only [if_pos hg, mul_one]
      omega
    · simp only [if_neg hg, mul_zero, add_zero]
      omega
  have hsum := Finset.sum_le_sum hpoint
  have htotal : 4 * (∑ o ∈ outcomes, g o) ≤
      L * outcomes.card + 3 * L * countWhere outcomes (fun o => L ≤ 4 * g o) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, ← countWhere_eq_sum,
      Nat.cast_id, Nat.mul_comm outcomes.card L] using hsum
  have hscaled : L * outcomes.card ≤
      L * (3 * countWhere outcomes (fun o => L ≤ 4 * g o)) := by
    nlinarith
  exact (mul_le_mul_left hL).mp hscaled

/-- Finite sparse-bin joint-control theorem. Given a nonempty set of selected
values and the two per-value marginal quarter-failure bounds, at least one
third of all outcomes retain at least one quarter of the selected values
jointly. Its only probabilistic inputs are the explicit marginal counts. -/
theorem one_third_outcomes_have_quarter_good_values
    {Ω ι : Type*} (outcomes : Finset Ω) (values : Finset ι)
    (badIsolation badSize : Ω → ι → Prop)
    (hValues : values.Nonempty)
    (hIsolation : ∀ v ∈ values,
      4 * countWhere outcomes (fun o => badIsolation o v) ≤ outcomes.card)
    (hSize : ∀ v ∈ values,
      4 * countWhere outcomes (fun o => badSize o v) ≤ outcomes.card) :
    outcomes.card ≤ 3 * countWhere outcomes
      (fun o => values.card ≤ 4 * goodValueCount values badIsolation badSize o) := by
  classical
  have hEach : ∀ v ∈ values, outcomes.card ≤
      2 * countWhere outcomes (fun o => ¬ badIsolation o v ∧ ¬ badSize o v) := by
    intro v hv
    exact joint_good_half outcomes (fun o => badIsolation o v)
      (fun o => badSize o v) (hIsolation v hv) (hSize v hv)
  have hsum := Finset.sum_le_sum hEach
  have hMass : values.card * outcomes.card ≤
      2 * ∑ o ∈ outcomes, goodValueCount values badIsolation badSize o := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    rw [double_count] at hsum
    exact hsum
  apply many_large_rows outcomes (goodValueCount values badIsolation badSize)
    values.card (Finset.card_pos.mpr hValues) _ hMass
  intro o ho
  exact countWhere_le_card values _

/-- Composition of the finite union bound, Markov bound, and joint-control
argument. The remaining hypotheses are pairwise residue-collision counts and
per-value mean bin-size estimates. For a uniform finite family of primes,
these are precisely the two estimates to be supplied by number theory and
frequency accounting; their joint good-outcome conclusion is derived here. -/
theorem sparse_bin_control_of_pair_counts_and_bin_mass
    {Ω ι κ : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (values : Finset ι) (residue : Ω → ι → κ)
    (binSize : Ω → ι → ℝ) (beta : ℝ) (C : ℕ)
    (hValues : values.Nonempty) (hBeta : 0 < beta)
    (hPair : ∀ v ∈ values, ∀ u ∈ values, u ≠ v →
      countWhere outcomes (fun o => residue o u = residue o v) ≤ C)
    (hPairBudget : 4 * (values.card - 1) * C ≤ outcomes.card)
    (hNonneg : ∀ v ∈ values, ∀ o ∈ outcomes, 0 ≤ binSize o v)
    (hMass : ∀ v ∈ values,
      (∑ o ∈ outcomes, binSize o v) ≤ beta * outcomes.card) :
    outcomes.card ≤ 3 * countWhere outcomes (fun o =>
      values.card ≤ 4 * countWhere values (fun v =>
        (∀ u ∈ values, residue o u = residue o v → u = v) ∧
          binSize o v ≤ 4 * beta)) := by
  classical
  have hIsolation : ∀ v ∈ values,
      4 * countWhere outcomes (fun o => ∃ u ∈ values,
        u ≠ v ∧ residue o u = residue o v) ≤ outcomes.card := by
    intro v hv
    have hcount := isolation_count_le_card_mul outcomes values residue v C (by
      intro u hu
      exact hPair v hv u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1)
    rw [Finset.card_erase_of_mem hv] at hcount
    nlinarith
  have hSize : ∀ v ∈ values,
      4 * countWhere outcomes (fun o => 4 * beta < binSize o v) ≤ outcomes.card := by
    intro v hv
    exact quarter_bad_count_of_bin_mass outcomes (fun o => binSize o v)
      beta hBeta (hNonneg v hv) (hMass v hv)
  have hmain := one_third_outcomes_have_quarter_good_values outcomes values
    (fun o v => ∃ u ∈ values, u ≠ v ∧ residue o u = residue o v)
    (fun o v => 4 * beta < binSize o v) hValues hIsolation hSize
  have hIsoIff : ∀ o v,
      (¬ ∃ u ∈ values, u ≠ v ∧ residue o u = residue o v) ↔
        (∀ u ∈ values, residue o u = residue o v → u = v) := by
    intro o v
    constructor
    · intro h u hu heq
      by_contra hne
      exact h ⟨u, hu, hne, heq⟩
    · intro h hex
      obtain ⟨u, hu, hne, heq⟩ := hex
      exact hne (h u hu heq)
  simpa only [goodValueCount, hIsoIff, not_lt] using hmain

/-- A nonempty finite sample space turns the one-third cardinal inequality
into an actual uniform probability lower bound and a witnessing outcome.
This separates the valid empty-space counting identity from probability. -/
theorem probability_and_exists_of_one_third_count {Ω : Type*}
    (outcomes : Finset Ω) (good : Ω → Prop)
    (hOutcomes : outcomes.Nonempty)
    (hCount : outcomes.card ≤ 3 * countWhere outcomes good) :
    (1 : ℝ) / 3 ≤ (countWhere outcomes good : ℝ) / outcomes.card ∧
      ∃ o ∈ outcomes, good o := by
  classical
  have hCardPos : 0 < outcomes.card := Finset.card_pos.mpr hOutcomes
  have hCardPosReal : (0 : ℝ) < outcomes.card := by exact_mod_cast hCardPos
  have hCountReal : (outcomes.card : ℝ) ≤
      3 * (countWhere outcomes good : ℝ) := by exact_mod_cast hCount
  constructor
  · apply (le_div_iff₀ hCardPosReal).mpr
    linarith
  · have hGoodPos : 0 < countWhere outcomes good := by omega
    unfold countWhere at hGoodPos
    obtain ⟨o, ho⟩ := Finset.card_pos.mp hGoodPos
    exact ⟨o, (Finset.mem_filter.mp ho).1, (Finset.mem_filter.mp ho).2⟩

/-- Nonvacuous probabilistic form of the sparse-bin control theorem: for a
uniform outcome from a nonempty finite family, the probability of retaining
at least one quarter of the selected values in isolated size-controlled bins
is at least one third, and at least one such outcome exists. -/
theorem sparse_bin_probability_and_existence
    {Ω ι κ : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (values : Finset ι) (residue : Ω → ι → κ)
    (binSize : Ω → ι → ℝ) (beta : ℝ) (C : ℕ)
    (hOutcomes : outcomes.Nonempty) (hValues : values.Nonempty) (hBeta : 0 < beta)
    (hPair : ∀ v ∈ values, ∀ u ∈ values, u ≠ v →
      countWhere outcomes (fun o => residue o u = residue o v) ≤ C)
    (hPairBudget : 4 * (values.card - 1) * C ≤ outcomes.card)
    (hNonneg : ∀ v ∈ values, ∀ o ∈ outcomes, 0 ≤ binSize o v)
    (hMass : ∀ v ∈ values,
      (∑ o ∈ outcomes, binSize o v) ≤ beta * outcomes.card) :
    (1 : ℝ) / 3 ≤
      (countWhere outcomes (fun o => values.card ≤ 4 * countWhere values (fun v =>
        (∀ u ∈ values, residue o u = residue o v → u = v) ∧
          binSize o v ≤ 4 * beta)) : ℝ) / outcomes.card ∧
    ∃ o ∈ outcomes, values.card ≤ 4 * countWhere values (fun v =>
      (∀ u ∈ values, residue o u = residue o v → u = v) ∧
        binSize o v ≤ 4 * beta) := by
  exact probability_and_exists_of_one_third_count outcomes _ hOutcomes
    (sparse_bin_control_of_pair_counts_and_bin_mass outcomes values residue
      binSize beta C hValues hBeta hPair hPairBudget hNonneg hMass)

/-- Good values selected from a set remain distinct after taking residues,
provided the isolation condition excludes every other selected value in the
same residue. The resulting image is the set of distinct good bins. -/
theorem isolated_image_card {ι κ : Type*} [DecidableEq κ]
    (values : Finset ι) (good : ι → Prop) (residue : ι → κ)
    (hIsolation : ∀ v ∈ values, good v →
      ∀ u ∈ values, residue u = residue v → u = v) :
    (by classical exact ((values.filter good).image residue).card) =
      countWhere values good := by
  classical
  apply Finset.card_image_iff.mpr
  intro u hu v hv heq
  exact hIsolation v (Finset.mem_filter.mp hv).1
    (Finset.mem_filter.mp hv).2 u (Finset.mem_filter.mp hu).1 heq

end PESS.SparseBinControl
