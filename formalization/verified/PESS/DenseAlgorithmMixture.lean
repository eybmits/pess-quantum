module
public import PESS.DenseAlgorithmFibers
public import PESS.DenseAlgorithmRanked

@[expose] public section

/-!
# Generated-prime mixture of actual dense-bin procedures

The quantitative constants are fixed executable natural expressions.
A generated prime index and padded label select a concrete bin; its actual
rank decoder feeds the sampled-dictionary quantum procedure. The theorem
composes the already-proved bin moments and executed success laws.
-/

namespace PESS.DenseAlgorithmMixture

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmFibers
open PESS.DenseAlgorithmRanked PESS.PrimeHashList

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def searchBound (M S : ℕ) : ℕ := 64 * (M / S + 1)

def sampleSize (j : ℕ) : ℕ := 1024 * primeRange j

def numerator (S Δ : ℕ) : ℕ := 4 * S * Δ

/-- The padded quantum source is bounded by an executable integer quotient. -/
theorem source_bound (b M S : ℕ) (hS : 0 < S)
    (hb : (b : ℝ) ≤ 32 * M / S) : 2 * b ≤ searchBound M S := by
  have hq := (PESS.SearchBudget.quotient_bounds M S hS).2
  rw [mul_div_assoc] at hb
  have hr : (2 * b : ℕ) ≤ (searchBound M S : ℝ) := by
    unfold searchBound
    push_cast
    nlinarith
  exact_mod_cast hr

theorem sample_budget (M S Δ j : ℕ) (hS : 0 < S) (hdense : M ≤ S * Δ) :
    8 * (32 * (M : ℝ) / S) ≤ (sampleSize j : ℝ) * ((Δ : ℝ) / (4 * primeRange j)) := by
  have hP : (primeRange j : ℝ) ≠ 0 := by
    exact_mod_cast (show primeRange j ≠ 0 from NeZero.ne _)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (M : ℝ) / S ≤ Δ := by
    apply (div_le_iff₀ hSr).mpr
    exact_mod_cast (by simpa [mul_comm] using hdense)
  have heq : (sampleSize j : ℝ) * ((Δ : ℝ) / (4 * primeRange j)) = 256 * Δ := by
    unfold sampleSize
    push_cast
    field_simp
    ring
  rw [heq]
  simp only [mul_div_assoc]
  nlinarith

theorem sample_threshold (M S Δ j : ℕ) (hM : 0 < M) (hS : 0 < S) :
    (numerator S Δ : ℝ) / M =
      (sampleSize j : ℝ) * ((Δ : ℝ) / (4 * primeRange j)) / (2 * (32 * M / S)) := by
  have hP : (primeRange j : ℝ) ≠ 0 := by exact_mod_cast (show primeRange j ≠ 0 from NeZero.ne _)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold numerator sampleSize
  push_cast
  field_simp
  ring

abbrev Choice (j : ℕ) := Fin (2 ^ j) × Fin (primeRange j)

def primeAttempt (key : X → ℤ) (domain : Finset X) (j S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2)) :
    Law (Option (X × X)) :=
  bindLaw (primeLaw j) (fun z =>
    (ranker z).attempt key (sampleSize j) (searchBound domain.card S) (numerator S Δ) domain.card)

/-- Explicit sample/search parameters give the constant bound on every good prime bin. -/
theorem selected_bin_success (key : X → ℤ) (domain : Finset X) (j S Δ : ℕ)
    (hM : 0 < domain.card) (hS : 0 < S) (hΔ : 0 < Δ) (hdense : domain.card ≤ S * Δ)
    (z : Choice j) (D : Ranked (binDomain key domain (primeHash j z.1) z.2))
    (hb : ((binDomain key domain (primeHash j z.1) z.2).card : ℝ) ≤ 32 * domain.card / S)
    (hF : (Δ : ℝ) / (4 * primeRange j) ≤
      ((binDomain key domain (primeHash j z.1) z.2).card -
        ((binDomain key domain (primeHash j z.1) z.2).image key).card : ℕ)) :
    (31 : ℝ) / 256 ≤
      success (D.attempt key (sampleSize j) (searchBound domain.card S) (numerator S Δ) domain.card) := by
  apply D.attempt_success key (sampleSize j) (searchBound domain.card S) (numerator S Δ) domain.card
    (source_bound _ _ _ hS hb) (by unfold numerator; positivity) hM
    (32 * domain.card / S) ((Δ : ℝ) / (4 * primeRange j))
    (div_pos (by exact_mod_cast hΔ) (mul_pos (by norm_num)
      (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (primeRange j))))))
    hb hF (sample_budget domain.card S Δ j hS hdense)
  exact (sample_threshold domain.card S Δ j hM hS).le

/-- No sampling or quantum success assumption is present in the full few-pairs composition. -/
theorem primeAttempt_success (key : X → ℤ) (domain : Finset X) (j L S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2))
    (hM : 0 < domain.card) (hS : 0 < S) (hΔ : 0 < Δ) (hdense : domain.card ≤ S * Δ)
    (hF : Δ ≤ domain.card - (domain.image key).card)
    (hsize : S * L ≤ 2 ^ j)
    (hbound : ∀ u v : Keys key domain, u ≠ v → (v.val - u.val).natAbs < 2 ^ L)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile key domain) : ℝ) < (Δ : ℝ) ^ 2 / S) :
    31 * S / (2048 * primeRange j) ≤ success (primeAttempt key domain j S Δ ranker) := by
  classical
  let E : Choice j → Prop := fun z =>
    ((binDomain key domain (primeHash j z.1) z.2).card : ℝ) ≤ 32 * domain.card / S ∧
    (Δ : ℝ) / (4 * primeRange j) ≤
      ((binDomain key domain (primeHash j z.1) z.2).card -
        ((binDomain key domain (primeHash j z.1) z.2).image key).card : ℕ)
  have hE : (S : ℝ) / (8 * primeRange j) ≤ (primeLaw j).mass E :=
    prime_good_actual key domain j L S Δ hM (by exact_mod_cast hΔ) (by exact_mod_cast hS)
      (by exact_mod_cast hF) (by exact_mod_cast hsize) hbound hfew
  have hpoint (z : Choice j) : (31 / 256 : ℝ) * (if E z then (1 : ℝ) else 0) ≤
      success ((ranker z).attempt key (sampleSize j) (searchBound domain.card S) (numerator S Δ) domain.card) := by
    by_cases he : E z
    · rw [ite_eq_left he, mul_one]
      exact selected_bin_success key domain j S Δ hM hS hΔ hdense z (ranker z) he.1 he.2
    · rw [ite_eq_right he, mul_zero]
      exact success_nonneg _
  have hm := (primeLaw j).expect_mono hpoint
  rw [Law.expect_mul_const] at hm
  have hm' : (31 / 256 : ℝ) * (primeLaw j).mass E ≤
      (primeLaw j).expect (fun z => success ((ranker z).attempt key (sampleSize j)
        (searchBound domain.card S) (numerator S Δ) domain.card)) := by
    simpa only [Law.mass, Law.restricted] using hm
  rw [primeAttempt, bind_success]
  calc
    31 * (S : ℝ) / (2048 * primeRange j) = (31 / 256 : ℝ) * ((S : ℝ) / (8 * primeRange j)) := by ring
    _ ≤ (31 / 256 : ℝ) * (primeLaw j).mass E := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ ≤ _ := hm'

/-- A finite number of fresh prime-bin attempts; only a natural quotient is needed. -/
def repetitions (j S : ℕ) : ℕ := 256 * (primeRange j / S + 1)

def primeSolver (key : X → ℤ) (domain : Finset X) (j S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2)) :
    Law (Option (X × X)) :=
  PESS.ProbabilisticControl.retryLaw (primeAttempt key domain j S Δ ranker) (repetitions j S)

theorem repetitions_budget (j S : ℕ) (hS : 0 < S) :
    2 ≤ (repetitions j S : ℝ) * (31 * S / (2048 * primeRange j)) := by
  have hP : (0 : ℝ) < primeRange j := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (primeRange j)))
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hq := (PESS.SearchBudget.quotient_bounds (primeRange j) S hS).2
  have hmul : (primeRange j : ℝ) ≤ ((primeRange j / S : ℕ) + 1) * S :=
    ((div_lt_iff₀ hSr).mp hq).le
  unfold repetitions
  push_cast
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2048 * primeRange j)).mpr
  nlinarith

/-- Constant success after the explicit capped repetition schedule. -/
theorem primeSolver_success (key : X → ℤ) (domain : Finset X) (j L S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2))
    (hM : 0 < domain.card) (hS : 0 < S) (hΔ : 0 < Δ) (hdense : domain.card ≤ S * Δ)
    (hF : Δ ≤ domain.card - (domain.image key).card)
    (hsize : S * L ≤ 2 ^ j)
    (hbound : ∀ u v : Keys key domain, u ≠ v → (v.val - u.val).natAbs < 2 ^ L)
    (hfew : (PESS.ExcessProfile.orderedPairs (profile key domain) : ℝ) < (Δ : ℝ) ^ 2 / S) :
    (2 : ℝ) / 3 ≤ success (primeSolver key domain j S Δ ranker) := by
  apply PESS.ProbabilisticControl.retry_two_thirds
  rw [← PESS.ProbabilisticControl.attempt_sum_some]
  have hs := primeAttempt_success key domain j L S Δ ranker hM hS hΔ hdense hF hsize hbound hfew
  exact (repetitions_budget j S hS).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

/-- All prime-bin attempts retain exact witnesses under arbitrary parameter guesses. -/
theorem primeAttempt_output_valid (key : X → ℤ) (domain : Finset X) (j S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2))
    (v : X × X) (hbad : ¬PESS.DenseAlgorithmBin.ValidPair key domain v) :
    (primeAttempt key domain j S Δ ranker).weight (some v) = 0 := by
  unfold primeAttempt bindLaw
  apply Finset.sum_eq_zero
  intro z _
  rw [(ranker z).attempt_output_valid]
  · ring
  · intro hv
    exact hbad ⟨binDomain_subset key domain (primeHash j z.1) z.2 hv.1,
      binDomain_subset key domain (primeHash j z.1) z.2 hv.2.1, hv.2.2⟩

theorem primeSolver_output_valid (key : X → ℤ) (domain : Finset X) (j S Δ : ℕ)
    (ranker : ∀ z : Choice j, Ranked (binDomain key domain (primeHash j z.1) z.2))
    (v : X × X) (hbad : ¬PESS.DenseAlgorithmBin.ValidPair key domain v) :
    (primeSolver key domain j S Δ ranker).weight (some v) = 0 := by
  apply PESS.ProbabilisticControl.retry_preserves_support
    (primeAttempt key domain j S Δ ranker) (PESS.DenseAlgorithmBin.ValidPair key domain)
  · exact primeAttempt_output_valid key domain j S Δ ranker
  · exact hbad

end

end PESS.DenseAlgorithmMixture
