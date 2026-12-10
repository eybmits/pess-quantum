import Analysis.IntegerSmallPlan
import Historical.IntegerSmallPrefix

/-! The small-distance experiment starts at the original unsorted input.
The dyadic prefix, modulus, carry and returned original-index decoder are the
values computed by IntegerSmallPlan.make. -/
namespace PESS.IntegerSmallRun
open IntegerStructure IntegerKey IntegerPermutation IntegerHeadlineBudget
open IntegerSmallPlan DenseBin DenseAlgorithmLaw

abbrev Small {n : ℕ} (a : Fin n → ℕ) :=
  distance (weights (sorted a) n)^2 ≤ ((2^budgetBits n:ℕ):ℤ)^2*2^n

theorem window_ok {n : ℕ} (a : Fin n → ℕ) (hn : 32≤n) (small : Small a) :
    8*distance (weights (sorted a) n) ≤ 2^n := by
  let N : ℤ := 2^n
  let S : ℤ := 2^budgetBits n
  let A := distance (weights (sorted a) n)
  have nn : 0≤N := by dsimp [N]; positivity
  have hs : S ≤ (2:ℤ)^(9*n/32) :=
    pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (budgetBits_le_old n)
  have bg : 64*S^2 ≤ N := calc
    64*S^2 ≤ 64*((2:ℤ)^(9*n/32))^2 := by gcongr
    _ ≤ N := IntegerHeadlineStructure.headline_budget hn
  have sm : A^2 ≤ S^2*N := by simpa only [Small,A,S,N,Nat.cast_pow,Nat.cast_ofNat] using small
  by_contra! bad
  have sq := mul_self_lt_mul_self nn bad
  have bound := mul_le_mul_of_nonneg_right bg nn
  change N*N < (8*A)*(8*A) at sq
  nlinarith only [sq,bound,sm]

/-- Fixed small-distance branch. Selection depends on visible sorted weights,
and the dense fallback is attempted exactly after an unsuccessful low branch. -/
noncomputable def run {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hn : 32≤n) (small : Small a) : Law (Option (Finset (Fin n) × Finset (Fin n))) :=
  let p := make a hp (window_ok a hn small)
  letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  AlgorithmComposition.push (IntegerSmallPrefix.prefixRun n p.key.q p.weights p.key.fits)
    (fun xy => p.key.liftPair xy.1 xy.2)

/-- Bounded error and support are joint properties of the same original-input
law, including early tests, padded fallback, and deterministic lifting. -/
theorem run_correct {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hn : 32≤n) (small : Small a) :
    (2:ℝ)/3 ≤ success (run a hp hn small) ∧
      ∀ u, ¬(u.1≠u.2 ∧ value a u.1=value a u.2) → (run a hp hn small).weight (some u)=0 := by
  let p := make a hp (window_ok a hn small)
  let : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let A := distance (weights (sorted a) n)
  have sm : A^2 ≤ ((2^budgetBits n:ℕ):ℤ)^2*2^n := small
  have pop : (2:ℤ)^p.m < 16*A := p.upper
  have sq := mul_self_lt_mul_self (show (0:ℤ)≤2^p.m by positivity) pop
  have fit : (2^p.m)^2 < 256*2^n*(2^budgetBits n)^2 := by
    exact_mod_cast (show ((2:ℤ)^p.m)^2 < 256*2^n*((2^budgetBits n:ℕ):ℤ)^2 by nlinarith only [sq,sm])
  have h := IntegerSmallPrefix.prefix_correct n p.key.q p.weights p.key.fits p.len fit
  constructor
  · rw [run,AlgorithmComposition.push_success]; exact h.1
  · apply AlgorithmComposition.push_support _ _ _ _ h.2
    intro u hu
    exact p.key.valid u.1 u.2 hu.1 hu.2

end PESS.IntegerSmallRun
