module

public import PESS.QuantumPaddedExecution

@[expose] public section

/-!
# Actual capped quantum witness search on a padded register

The source is the uniform state on Fin R x Fin 4, where R is the first
power of two at least the finite domain size. Invalid ranks are rejected,
and only tag zero is marked. Output weights come from the actual recursive
reflection/phase-oracle execution and exact predicate validation.

Both fixed and supplied iteration caps are supported. The latter proves
multiplicity-sensitive search. Efficient implementation of the domain's
rank/unrank equivalence and predicate is a separate refinement obligation.
-/

namespace PESS.SearchExecution

open scoped BigOperators
open QuantumAmplification QuantumExcessExecution QuantumPaddedExecution

variable {X : Type*} [Fintype X] [Nonempty X]

def searchDimension (X : Type*) [Fintype X] : ℕ := sourceDimension (Fintype.card X)

theorem searchDimension_bounds :
    Fintype.card X ≤ searchDimension X ∧ searchDimension X < 2 * Fintype.card X := by
  let : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  exact sourceDimension_bounds _

noncomputable def index (x : X) : Fin (searchDimension X) :=
  ⟨(Fintype.equivFin X x).val, lt_of_lt_of_le (Fintype.equivFin X x).isLt searchDimension_bounds.1⟩

noncomputable def decode (j : Fin (searchDimension X)) : X :=
  if h : j.val < Fintype.card X then (Fintype.equivFin X).symm ⟨j.val, h⟩
  else Classical.choice (inferInstance : Nonempty X)

theorem decode_index (x : X) : decode (index x) = x := by
  simp [decode, index, (Fintype.equivFin X x).isLt]

theorem index_decode (j : Fin (searchDimension X)) (hj : j.val < Fintype.card X) :
    index (decode j) = j := by
  apply Fin.ext
  simp [index, decode, hj]

theorem index_valid (x : X) : (index x).val < Fintype.card X :=
  (Fintype.equivFin X x).isLt

theorem sum_over_indices {M : Type*} [AddCommMonoid M] (f : X → M) :
    (∑ j : Fin (searchDimension X), if j.val < Fintype.card X then f (decode j) else 0) =
      ∑ x, f x := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => decode j)
  · intro j hj
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have hidx := congrArg index hij
    rwa [index_decode i (Finset.mem_filter.mp hi).2, index_decode j (Finset.mem_filter.mp hj).2] at hidx
  · intro x hx
    exact ⟨index x, by simp [index_valid], decode_index x⟩
  · intro j hj
    rfl

abbrev SearchBasis (X : Type*) [Fintype X] := Fin (searchDimension X) × Fin 4

noncomputable def searchMark (p : X → Bool) (x : SearchBasis X) : Bool :=
  if x.1.val < Fintype.card X then p (decode x.1) && decide (x.2 = 0) else false

noncomputable def uniformSource : State (SearchBasis X) :=
  fun _ => (1 : ℂ) / (Real.sqrt (4 * searchDimension X) : ℂ)

def markedCount (p : X → Bool) : ℕ := (Finset.univ.filter fun x => p x = true).card

def searchCap (X : Type*) [Fintype X] : ℕ := naturalIterationCap (Fintype.card X)

omit [Nonempty X] in
theorem uniformSource_normSq (x : SearchBasis X) :
    Complex.normSq (uniformSource x) = 1 / (4 * searchDimension X) := by
  unfold uniformSource
  rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]

omit [Nonempty X] in
theorem uniformSource_mass : mass (uniformSource : State (SearchBasis X)) = 1 := by
  unfold mass
  simp only [uniformSource_normSq, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hR : (searchDimension X : ℝ) ≠ 0 := by
    exact_mod_cast (sourceDimension_pos (Fintype.card X)).ne'
  field_simp

theorem markedMass_searchMark (p : X → Bool) (v : State (SearchBasis X)) :
    markedMass (searchMark p) v =
      ∑ x, if p x then Complex.normSq (v (index x, 0)) else 0 := by
  unfold markedMass searchMark
  rw [Fintype.sum_prod_type]
  have hterm (j : Fin (searchDimension X)) :
      (∑ t : Fin 4, if (if j.val < Fintype.card X then p (decode j) && decide (t = 0) else false) then
        Complex.normSq (v (j, t)) else 0) =
      if j.val < Fintype.card X then
        (if p (decode j) then Complex.normSq (v (index (decode j), 0)) else 0) else 0 := by
    by_cases hj : j.val < Fintype.card X
    · rw [index_decode j hj]
      cases p (decode j) <;> simp [hj]
    · simp [hj]
  simp_rw [hterm]
  exact sum_over_indices (fun x => if p x then Complex.normSq (v (index x, 0)) else 0)

theorem uniform_markedMass (p : X → Bool) :
    markedMass (searchMark p) uniformSource = (markedCount p : ℝ) / (4 * searchDimension X) := by
  rw [markedMass_searchMark]
  simp_rw [uniformSource_normSq]
  rw [← Finset.sum_filter]
  simp [markedCount, div_eq_mul_inv]

omit [Nonempty X] in
theorem markedCount_le (p : X → Bool) : markedCount p ≤ Fintype.card X :=
  Finset.card_filter_le _ _

omit [Nonempty X] in
theorem markedCount_pos (p : X → Bool) (h : ∃ x, p x = true) : 0 < markedCount p := by
  apply Finset.card_pos.mpr
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simp [hx]⟩

theorem uniform_marked_le_quarter (p : X → Bool) :
    markedMass (searchMark p) uniformSource ≤ 1 / 4 := by
  rw [uniform_markedMass]
  have hR : (0 : ℝ) < searchDimension X := by exact_mod_cast sourceDimension_pos (Fintype.card X)
  have hC : (markedCount p : ℝ) ≤ searchDimension X := by
    exact_mod_cast (markedCount_le p).trans searchDimension_bounds.1
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * searchDimension X)).2
  linarith

theorem uniform_marked_lower (p : X → Bool) (h : ∃ x, p x = true) :
    1 / (64 * (Fintype.card X : ℝ)) ≤ markedMass (searchMark p) uniformSource := by
  rw [uniform_markedMass]
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hR : (0 : ℝ) < searchDimension X := by exact_mod_cast sourceDimension_pos (Fintype.card X)
  have hRN : (searchDimension X : ℝ) ≤ 2 * Fintype.card X := by
    exact_mod_cast searchDimension_bounds.2.le
  have hC : (1 : ℝ) ≤ markedCount p := by exact_mod_cast markedCount_pos p h
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Fintype.card X)
    (by positivity : (0 : ℝ) < 4 * searchDimension X)).2
  nlinarith

/-- Actual validated output weights, with a supplied strict natural iteration cap. -/
noncomputable def cappedOutputWeight (p : X → Bool) (L : ℕ) (x : X) : ℝ :=
  if p x then (∑ j ∈ Finset.range L,
      Complex.normSq (run uniformSource (searchMark p) j (index x, 0))) / L else 0

theorem cappedOutputWeight_nonneg (p : X → Bool) (L : ℕ) (x : X) :
    0 ≤ cappedOutputWeight p L x := by
  unfold cappedOutputWeight
  split
  · apply div_nonneg
    · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    · positivity
  · rfl

theorem cappedOutputWeight_invalid (p : X → Bool) (L : ℕ) (x : X) (hx : p x = false) :
    cappedOutputWeight p L x = 0 := by simp [cappedOutputWeight, hx]

theorem cappedOutputWeight_sum (p : X → Bool) (L : ℕ) :
    (∑ x, cappedOutputWeight p L x) = randomizedSuccess uniformSource (searchMark p) L := by
  unfold cappedOutputWeight randomizedSuccess
  simp_rw [markedMass_searchMark]
  have hite (x : X) :
      (if p x = true then
        (∑ j ∈ Finset.range L, Complex.normSq (run uniformSource (searchMark p) j (index x, 0))) / L else 0) =
      (∑ j ∈ Finset.range L,
        if p x = true then Complex.normSq (run uniformSource (searchMark p) j (index x, 0)) else 0) / L := by
    cases p x <;> simp
  simp_rw [hite]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem cappedOutputWeight_sum_le_one (p : X → Bool) (L : ℕ) :
    (∑ x, cappedOutputWeight p L x) ≤ 1 := by
  by_cases hL : L = 0
  · simp [cappedOutputWeight, hL]
  · rw [cappedOutputWeight_sum]
    exact randomizedSuccess_le_one _ _ uniformSource_mass _ (Nat.pos_of_ne_zero hL)

/-- Multiplicity-sensitive actual search. The lower bound affects success only;
the supplied cap and exact validation remain defined for incorrect guesses.
-/
theorem capped_search_success (p : X → Bool) (L : ℕ) (K : ℝ)
    (hK : 0 < K) (hmarked : K ≤ markedCount p)
    (hcap : 1 ≤ (L : ℝ) * Real.sqrt (3 * (K / (4 * searchDimension X)))) :
    (1 : ℝ) / 4 ≤ ∑ x, cappedOutputWeight p L x := by
  rw [cappedOutputWeight_sum]
  have hR : (0 : ℝ) < searchDimension X := by exact_mod_cast sourceDimension_pos (Fintype.card X)
  apply randomized_source_cap _ _ uniformSource_mass (K / (4 * searchDimension X)) L
    (by positivity) ?_ (uniform_marked_le_quarter p) hcap
  rw [uniform_markedMass]
  exact div_le_div_of_nonneg_right hmarked (by positivity)

noncomputable def outputWeight (p : X → Bool) (x : X) : ℝ := cappedOutputWeight p (searchCap X) x

theorem outputWeight_nonneg (p : X → Bool) (x : X) : 0 ≤ outputWeight p x :=
  cappedOutputWeight_nonneg p _ x

theorem outputWeight_invalid (p : X → Bool) (x : X) (hx : p x = false) :
    outputWeight p x = 0 := cappedOutputWeight_invalid p _ x hx

theorem outputWeight_sum (p : X → Bool) :
    (∑ x, outputWeight p x) = randomizedSuccess uniformSource (searchMark p) (searchCap X) :=
  cappedOutputWeight_sum p _

theorem search_success (p : X → Bool) (h : ∃ x, p x = true) :
    (1 : ℝ) / 4 ≤ ∑ x, outputWeight p x := by
  rw [outputWeight_sum]
  exact randomized_source_cap uniformSource (searchMark p) uniformSource_mass
    (1 / (64 * Fintype.card X)) (searchCap X) (by positivity)
    (uniform_marked_lower p h) (uniform_marked_le_quarter p)
    (naturalIterationCap_valid (Fintype.card X) Fintype.card_pos)

theorem search_cap_bound : (searchCap X : ℝ) ≤ 32 * Real.sqrt (Fintype.card X) :=
  naturalIterationCap_bound _ Fintype.card_pos

theorem searchCap_pos : 0 < searchCap X := by unfold searchCap naturalIterationCap; positivity

theorem outputWeight_sum_le_one (p : X → Bool) : (∑ x, outputWeight p x) ≤ 1 :=
  cappedOutputWeight_sum_le_one p _

variable {Y : Type*} [DecidableEq Y] [DecidableEq X]

def firstPredicate (σ : X → Y) (r : Y) (x : X) : Bool := decide (σ x = r)

def secondPredicate (σ : X → Y) (r : Y) (x y : X) : Bool :=
  decide (σ y = r ∧ y ≠ x)

/-- Two real quantum search measurements, the second excluding the first witness. -/
noncomputable def pairWeight (σ : X → Y) (r : Y) (x y : X) : ℝ :=
  outputWeight (firstPredicate σ r) x * outputWeight (secondPredicate σ r x) y

theorem pairWeight_nonneg (σ : X → Y) (r : Y) (x y : X) :
    0 ≤ pairWeight σ r x y :=
  mul_nonneg (outputWeight_nonneg _ _) (outputWeight_nonneg _ _)

theorem pairWeight_valid (σ : X → Y) (r : Y) (x y : X)
    (h : pairWeight σ r x y ≠ 0) : σ x = r ∧ σ y = r ∧ x ≠ y := by
  have hx : firstPredicate σ r x = true := by
    by_contra hx
    have hf : firstPredicate σ r x = false := Bool.eq_false_iff.mpr hx
    have hz := outputWeight_invalid (firstPredicate σ r) x hf
    exact h (by simp [pairWeight, hz])
  have hy : secondPredicate σ r x y = true := by
    by_contra hy
    have hf : secondPredicate σ r x y = false := Bool.eq_false_iff.mpr hy
    have hz := outputWeight_invalid (secondPredicate σ r x) y hf
    exact h (by simp [pairWeight, hz])
  simp only [firstPredicate, decide_eq_true_eq] at hx
  simp only [secondPredicate, decide_eq_true_eq] at hy
  exact ⟨hx, hy.1, Ne.symm hy.2⟩

theorem pairWeight_sum_le_one (σ : X → Y) (r : Y) :
    (∑ x, ∑ y, pairWeight σ r x y) ≤ 1 := by
  simp only [pairWeight, ← Finset.mul_sum]
  calc
    _ ≤ ∑ x, outputWeight (firstPredicate σ r) x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (mul_le_mul_of_nonneg_left (outputWeight_sum_le_one _) (outputWeight_nonneg _ _)).trans_eq
        (mul_one _)
    _ ≤ 1 := outputWeight_sum_le_one _

theorem pairWeight_success (σ : X → Y) (r : Y)
    (htwo : ∃ a b, a ≠ b ∧ σ a = r ∧ σ b = r) :
    (1 : ℝ) / 16 ≤ ∑ x, ∑ y, pairWeight σ r x y := by
  obtain ⟨a, b, hab, ha, hb⟩ := htwo
  have hfirst : (1 : ℝ) / 4 ≤ ∑ x, outputWeight (firstPredicate σ r) x :=
    search_success _ ⟨a, by simp [firstPredicate, ha]⟩
  have hterm (x : X) : outputWeight (firstPredicate σ r) x / 4 ≤
      ∑ y, pairWeight σ r x y := by
    unfold pairWeight
    rw [← Finset.mul_sum]
    by_cases hx : σ x = r
    · have hex : ∃ y, secondPredicate σ r x y = true := by
        by_cases hxa : x = a
        · exact ⟨b, by simp [secondPredicate, hb, hxa, Ne.symm hab]⟩
        · exact ⟨a, by simp [secondPredicate, ha, Ne.symm hxa]⟩
      have hm := mul_le_mul_of_nonneg_left (search_success _ hex) (outputWeight_nonneg (firstPredicate σ r) x)
      nlinarith
    · have hz : outputWeight (firstPredicate σ r) x = 0 :=
        outputWeight_invalid _ _ (by simp [firstPredicate, hx])
      rw [hz]
      simp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  rw [← Finset.sum_div] at hsum
  linarith

end PESS.SearchExecution
