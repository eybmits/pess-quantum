module

public import Historical.Birthday
public import PESS.DenseAlgorithmRejection

@[expose] public section

/-! Selecting a useful residue bin from marginal coverage and a pair-hashing
bound. The dictionary, primes and residue are allowed to be correlated inside
one finite trial, subject only to the displayed marginal bounds. -/
namespace PESS.PaperBirthday

open scoped BigOperators
open DenseBin DenseAlgorithmSampling

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Coverage of three quarters of one key's designated inputs follows from
pointwise coverage. The coverage indicators need not be independent. -/
theorem covered_fraction (p : Law Ω) {b : ℕ} (hb : 0 < b)
    (covered : Ω → Finset (Fin b)) (ε : ℝ)
    (hm : ∀ i, p.mass (fun w => i ∉ covered w) ≤ ε) :
    1-4*ε ≤ p.mass (fun w => 3*(b:ℝ)/4 ≤ ((covered w).card : ℝ)) := by
  classical
  let X := fun w => hits Finset.univ (covered w)ᶜ
  have hX (w) : X w = (b:ℝ) - (covered w).card := by
    simp only [X, hits_eq_card, Finset.inter_univ, Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using (covered w).card_le_univ : (covered w).card ≤ b)]
  have he : p.expect X ≤ b*ε := by
    unfold X
    rw [expect_hits]
    calc
      _ ≤ ∑ _i : Fin b, ε := Finset.sum_le_sum (fun i _ => by simpa using hm i)
      _ = _ := by simp
  have mr := p.threshold_mul_mass_le X (fun w => by dsimp [X]; rw [hits_eq_card]; positivity) (b/4)
  have hr : (0:ℝ) < b := by exact_mod_cast hb
  have hbnd : p.mass (fun w => (b:ℝ)/4 < X w) ≤ 4*ε := by
    apply (le_of_mul_le_mul_left (a:=(b:ℝ)/4) _ (by positivity))
    nlinarith only [mr.trans he]
  have hcmp : (fun w => (b:ℝ)/4 < X w) =
      (fun w => ¬3*(b:ℝ)/4 ≤ ((covered w).card : ℝ)) := by
    funext w
    rw [hX]
    apply propext
    push Not
    constructor <;> intro h <;> linarith
  rw [hcmp, DenseAlgorithmRejection.mass_complement] at hbnd
  linarith

/-- Lower tail from the per-key first and distinct-key second moments. The
event explicitly counts good tier values in the actual sampled bin. -/
theorem many_good_keys (p : Law Ω) {m : ℕ} (selected : Ω → Finset (Fin m))
    (lo hi pair : ℝ) (hlo : 0 ≤ lo) (hpair : 0 ≤ pair)
    (hD : 0 < (m:ℝ)*hi + (m:ℝ)^2*pair)
    (single : ∀ i, lo ≤ p.mass (fun w => i ∈ selected w) ∧
                    p.mass (fun w => i ∈ selected w) ≤ hi)
    (both : ∀ i j, i ≠ j → p.mass (fun w => i ∈ selected w ∧ j ∈ selected w) ≤ pair) :
    ((m:ℝ)*lo)^2/(4*((m:ℝ)*hi + (m:ℝ)^2*pair)) ≤
      p.mass (fun w => (m:ℝ)*lo/2 ≤ ((selected w).card : ℝ)) := by
  classical
  let X := fun w => hits Finset.univ (selected w)
  let μ := (m:ℝ)*lo
  let D := (m:ℝ)*hi + (m:ℝ)^2*pair
  let E := fun w => μ/2 ≤ X w
  have μ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have mean : μ ≤ p.expect X := by
    unfold X
    rw [expect_hits]
    calc
      _ = ∑ _i : Fin m, lo := by simp [μ]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (single i).1
  have second : p.expect (fun w => X w ^ 2) ≤ D := by
    unfold X
    rw [expect_hits_square]
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((if i = j then hi else 0) + pair) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases he : i = j
        · subst j
          simpa using (le_trans (single i).2 (le_add_of_nonneg_right hpair))
        · simpa [he] using both i j he
      _ = _ := by simp [D, Finset.sum_add_distrib]; ring
  have clip : p.expect X ≤ p.restricted X E + μ/2 := by
    rw [← p.expect_const (μ/2)]
    unfold Law.restricted
    rw [← p.expect_add]
    apply p.expect_mono
    intro w
    by_cases h : μ/2 ≤ X w
    · simp [E,h]; linarith
    · simpa [E,h] using (le_of_not_ge h)
  have retained : μ/2 ≤ p.restricted X E := by linarith
  have hh : (μ/2)^2 ≤ D * p.mass E := calc
    _ ≤ (p.restricted X E)^2 := pow_le_pow_left₀ (by positivity) retained 2
    _ ≤ _ := (p.restricted_sq_le X E).trans (mul_le_mul_of_nonneg_right second (p.mass_nonneg E))
  have heq : E = (fun w => (m:ℝ)*lo/2 ≤ ((selected w).card : ℝ)) := by
    funext w
    simp [E, μ, X, hits_eq_card]
  rw [← heq]
  apply (div_le_iff₀ (by positivity)).2
  change μ^2 ≤ p.mass E * (4*D)
  nlinarith only [hh]

end
end PESS.PaperBirthday
