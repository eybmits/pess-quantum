module
public import PESS.DenseAlgorithmBinExecution

@[expose] public section

/-!
# Counted natural-rank execution with actual witness decoding

Power-of-two padding is a literal natural calculation. Changing the proof
of its dimension is only a type cast; the runtime register and its decoder
remain the natural binary rank register used by `BinExecution`.
-/

namespace PESS.DenseAlgorithmRankExecution

open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmRanked
open PESS.DenseAlgorithmExecution PESS.DenseAlgorithmBinPhysical
open PESS.DenseAlgorithmMixture PESS.DenseAlgorithmParameters PESS.PrimeHashList

def dimensionBits (b : ℕ) : ℕ := if b = 1 then 0 else (b - 1).log2 + 1

theorem dimension_eq (b : ℕ) :
    PESS.QuantumPaddedExecution.sourceDimension b = 2 ^ dimensionBits b := by
  unfold PESS.QuantumPaddedExecution.sourceDimension dimensionBits
  split_ifs <;> rfl

theorem dimensionBits_le (b ell : ℕ) (hb : b ≤ 2 ^ ell) : dimensionBits b ≤ ell + 1 := by
  unfold dimensionBits
  split_ifs with hone
  · omega
  · by_cases hz : b - 1 = 0
    · simp [hz]
    · have hpow : b - 1 < 2 ^ (ell + 1) := by
        rw [pow_succ]
        have hp := Nat.two_pow_pos ell
        omega
      have hl := (Nat.log2_lt hz).mpr hpow
      omega

noncomputable def castRun (n w : ℕ) [NeZero n] (hn : n = 2 ^ w)
    (key : Fin n → ℤ) (b : ℕ) (hb : b ≤ n) (k B num den : ℕ) :
    Execution (Option (Fin n × Fin n)) := by
  subst n
  exact PESS.DenseAlgorithmBinExecution.run key b hb k B num den

theorem castRun_output (n w : ℕ) [NeZero n] (hn : n = 2 ^ w)
    (key : Fin n → ℤ) (b : ℕ) (hb : b ≤ n) (k B num den : ℕ) :
    (castRun n w hn key b hb k B num den).output =
      PESS.DenseAlgorithmBin.binAttempt key (Finset.univ.filter (fun r => r.val < b)) k B num den := by
  subst n
  exact PESS.DenseAlgorithmBinExecution.run_output key b hb k B num den

theorem castRun_bounded (n w : ℕ) [NeZero n] (hn : n = 2 ^ w)
    (key : Fin n → ℤ) (b : ℕ) (hb : b ≤ n) (k B num den : ℕ) :
    (castRun n w hn key b hb k B num den).Bounded
      (binBudget w k (PESS.SearchBudget.rationalCap B num den)) := by
  subst n
  exact PESS.DenseAlgorithmBinExecution.run_bounded key b hb k B num den

variable {X : Type} [Fintype X] [DecidableEq X] {domain : Finset X}

/-- The same counted bin history returns actual decoded input witnesses. -/
noncomputable def run (D : Ranked domain) (key : X → ℤ) (k B num den : ℕ) :
    Execution (Option (X × X)) :=
  (castRun (PESS.QuantumPaddedExecution.sourceDimension D.size) (dimensionBits D.size)
    (dimension_eq D.size) (D.rankKey key) D.size D.size_le_dimension k B num den).mapped
    (fun o => o.bind D.decodePair)

theorem run_output (D : Ranked domain) (key : X → ℤ) (k B num den : ℕ) :
    (run D key k B num den).output = D.attempt key k B num den := by
  rw [run, Execution.mapped_output, castRun_output]
  rfl

omit [Fintype X] in
theorem run_bounded (D : Ranked domain) (key : X → ℤ) (k B num den : ℕ) :
    (run D key k B num den).Bounded
      (binBudget (dimensionBits D.size) k (PESS.SearchBudget.rationalCap B num den)) :=
  castRun_bounded _ _ _ _ _ _ _ _ _ _

omit [Fintype X] in
/-- This quantitative trace bound is attached to the exact decoded algorithm law. -/
theorem generated_bounded (D : Ranked domain) (key : X → ℤ) (S L ell M Δ : ℕ)
    (hS : 0 < S) (hL : 0 < L) (hSM : S ≤ M) (hSpow : S ≤ 2 ^ ell)
    (hΔ : 0 < Δ) (hD : D.size ≤ 2 ^ ell) :
    (run D key (sampleSize (listExponent (S * L)))
      (searchBound M S) (numerator S Δ) M).Bounded
      (16777216 * (width ell L : ℝ) ^ 4 * (S + (M : ℝ) / (S * Real.sqrt Δ))) := by
  have hw := dimensionBits_le D.size ell hD
  have hbudget := PESS.DenseAlgorithmCost.binBudget_polynomial
    (dimensionBits D.size) (sampleSize (listExponent (S * L)))
    (PESS.SearchBudget.rationalCap (searchBound M S) (numerator S Δ) M)
    (width ell L) S ((M : ℝ) / (S * Real.sqrt Δ))
    (by unfold width; omega) hS (by unfold width; omega)
    (generated_samples_le S L ell hS hL hSpow)
    (generated_rejectionCap_le S L ell hS hSpow)
    (PESS.DenseAlgorithmCost.generated_log_le S L ell hS hSpow)
    (by convert binCap_upper M S Δ hS hSM hΔ using 1; ring) (by positivity)
  intro h
  exact (run_bounded D key _ _ _ _ h).trans hbudget

end PESS.DenseAlgorithmRankExecution
