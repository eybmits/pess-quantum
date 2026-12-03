module

public import PESS.DenseAlgorithmDirect
public import PESS.DenseAlgorithmMixture
public import PESS.QuantumUniformSolver

@[expose] public section

/-!
# The complete dense algorithm without a collision-count oracle

Run the compact direct pair search, then the generated-prime bin algorithm
if the direct search fails. The implementation never asks which moment
regime holds. The proof uses the many/few ordered-pair dichotomy to show
that at least one executed branch has constant success. Preprocessing
collisions are returned immediately and checked through the actual split.
-/

namespace PESS.DenseAlgorithmFull

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmFibers DenseAlgorithmMixture
open CompactDictionary QuantumUniformSolver

variable {X L R K : Type*} [AddGroup K] [DecidableEq K]
  [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
variable (D : Split X L R K) (code : K → ℤ) (hcode : Function.Injective code)
  (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)

abbrev collisionKey := DenseAlgorithmDirect.key D code

variable (j S Δ : ℕ)
  (ranker : ∀ z : Choice j,
    DenseAlgorithmRanked.Ranked (binDomain (collisionKey D code) Finset.univ (primeHash j z.1) z.2))

/-- Both procedures are actually attempted; no second-moment value is an input. -/
noncomputable def combinedLaw : Law (Option (X × X)) :=
  thenLaw (DenseAlgorithmDirect.directSolver D code leftInputs S Δ)
    (primeSolver (collisionKey D code) Finset.univ j S Δ ranker)

theorem combinedLaw_support (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ collisionKey D code xy.1 = collisionKey D code xy.2)) :
    (combinedLaw D code leftInputs j S Δ ranker).weight (some xy) = 0 := by
  apply thenLaw_support _ _
    (fun xy => xy.1 ≠ xy.2 ∧ collisionKey D code xy.1 = collisionKey D code xy.2)
  · exact DenseAlgorithmDirect.directSolver_support D code leftInputs S Δ
  · intro v hv
    apply primeSolver_output_valid (collisionKey D code) Finset.univ j S Δ ranker v
    intro h
    exact hv h.2.2
  · exact hbad

include hcode hcomplete in
/-- The actual sequential law succeeds under the excess and dense-regime promises. -/
theorem combinedLaw_success
    (hclean : (prepared D code leftInputs).collision = none) (bits : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ) (hdense : Fintype.card X ≤ S * Δ)
    (hF : Δ ≤ Fintype.card X - (Finset.univ.image (collisionKey D code)).card)
    (hsize : S * bits ≤ 2 ^ j)
    (hbound : ∀ u v : Keys (collisionKey D code) Finset.univ,
      u ≠ v → (v.val - u.val).natAbs < 2 ^ bits) :
    (2 : ℝ) / 3 ≤ success (combinedLaw D code leftInputs j S Δ ranker) := by
  by_cases hmany : (Δ : ℝ) ^ 2 / S ≤
      ExcessProfile.orderedPairs (profile (collisionKey D code) Finset.univ)
  · have hs := DenseAlgorithmDirect.directSolver_success D code hcode leftInputs hcomplete
      hclean S Δ hS hΔ hmany
    have hf := thenLaw_failure_le_first
      (DenseAlgorithmDirect.directSolver D code leftInputs S Δ)
      (primeSolver (collisionKey D code) Finset.univ j S Δ ranker)
    rw [success, ProbabilisticControl.attempt_sum_some] at hs ⊢
    unfold combinedLaw
    linarith
  · have hfew : (ExcessProfile.orderedPairs (profile (collisionKey D code) Finset.univ) : ℝ) <
        (Δ : ℝ) ^ 2 / S := lt_of_not_ge hmany
    have hs := primeSolver_success (collisionKey D code) Finset.univ j bits S Δ ranker
      (by simpa using Fintype.card_pos) hS hΔ (by simpa using hdense)
      (by simpa using hF) hsize hbound hfew
    have hf := thenLaw_failure_le_second
      (DenseAlgorithmDirect.directSolver D code leftInputs S Δ)
      (primeSolver (collisionKey D code) Finset.univ j S Δ ranker)
    rw [success, ProbabilisticControl.attempt_sum_some] at hs ⊢
    unfold combinedLaw
    linarith

/-- First consume any exact collision discovered while sorting the left table. -/
noncomputable def solverLaw (embed : L → X) : Law (Option (X × X)) :=
  match (prepared D code leftInputs).collision with
  | none => combinedLaw D code leftInputs j S Δ ranker
  | some lr => pureLaw (some (embed lr.1, embed lr.2))

include hcode in
theorem solverLaw_support (zeroRight : R) (embed : L → X)
    (hembed : ∀ l, D.encode (embed l) = (l, zeroRight))
    (hn : leftInputs.Nodup) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (solverLaw D code leftInputs j S Δ ranker embed).weight (some xy) = 0 := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [solverLaw, hc]
    apply combinedLaw_support D code leftInputs j S Δ ranker xy
    simpa only [collisionKey, DenseAlgorithmDirect.key, hcode.eq_iff] using hbad
  | some lr =>
    have hv := internal_collision_lifts D code hcode leftInputs zeroRight embed hembed hn lr.1 lr.2 hc
    simp only [solverLaw, hc, pureLaw, Option.some.injEq]
    split_ifs with he
    · exact False.elim (hbad (by simpa only [← he] using hv))
    · rfl

include hcode hcomplete in
/-- End-to-end success of the dense branch, including preprocessing and both moment regimes. -/
theorem solverLaw_success (embed : L → X) (bits : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ) (hdense : Fintype.card X ≤ S * Δ)
    (hF : Δ ≤ Fintype.card X - (Finset.univ.image (collisionKey D code)).card)
    (hsize : S * bits ≤ 2 ^ j)
    (hbound : ∀ u v : Keys (collisionKey D code) Finset.univ,
      u ≠ v → (v.val - u.val).natAbs < 2 ^ bits) :
    (2 : ℝ) / 3 ≤ success (solverLaw D code leftInputs j S Δ ranker embed) := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [solverLaw, hc]
    exact combinedLaw_success D code hcode leftInputs hcomplete j S Δ ranker hc bits
      hS hΔ hdense hF hsize hbound
  | some lr => norm_num [solverLaw, hc, pure_success]

end PESS.DenseAlgorithmFull
