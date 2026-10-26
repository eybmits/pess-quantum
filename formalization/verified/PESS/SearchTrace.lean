module

public import PESS.DenseAlgorithmLaw
public import PESS.PrimeHash
public import PESS.QuantumHadamard

@[expose] public section

/-! Fixed-iteration Born laws and their actual fair-bit mixture. -/

namespace PESS.SearchTrace

open scoped BigOperators
open DenseBin DenseAlgorithmLaw QuantumAmplification SearchExecution QuantumHadamard

variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def outputWeightAt (p : X → Bool) (j : ℕ) (x : X) : ℝ :=
  if p x then Complex.normSq (run uniformSource (searchMark p) j (index x, 0)) else 0

theorem outputWeightAt_nonneg (p : X → Bool) (j : ℕ) (x : X) :
    0 ≤ outputWeightAt p j x := by
  unfold outputWeightAt
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem outputWeightAt_sum (p : X → Bool) (j : ℕ) :
    (∑ x, outputWeightAt p j x) = markedMass (searchMark p) (run uniformSource (searchMark p) j) :=
  (markedMass_searchMark p _).symm

theorem outputWeightAt_sum_le_one (p : X → Bool) (j : ℕ) :
    (∑ x, outputWeightAt p j x) ≤ 1 := by
  rw [outputWeightAt_sum]
  exact (markedMass_le_mass _ _).trans_eq (run_mass_normalized _ _ uniformSource_mass j)

/-- The normalized measurement law after exactly j actual amplification iterations. -/
noncomputable def searchLawAt (p : X → Bool) (j : ℕ) : Law (Option X) where
  weight o := match o with
    | none => 1 - ∑ x, outputWeightAt p j x
    | some x => outputWeightAt p j x
  weight_nonneg o := by
    cases o with
    | none => exact sub_nonneg.mpr (outputWeightAt_sum_le_one p j)
    | some x => exact outputWeightAt_nonneg p j x
  weight_sum := by rw [Fintype.sum_option]; ring

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A) (h : p.weight = q.weight) : p = q := by
  cases p; cases q; cases h; rfl

/-- Averaging the fixed executed iteration laws gives the previously analyzed capped search. -/
theorem searchLawAt_average (p : X → Bool) (cap : ℕ) [NeZero cap] :
    bindLaw (PrimeHash.uniformLaw (Fin cap)) (fun j => searchLawAt p j.val) = searchLaw p cap := by
  apply law_ext
  funext o
  have hsome (x : X) :
      (bindLaw (PrimeHash.uniformLaw (Fin cap)) (fun j => searchLawAt p j.val)).weight (some x) =
        (searchLaw p cap).weight (some x) := by
    cases hx : p x
    · simp [bindLaw, PrimeHash.uniformLaw, searchLawAt, outputWeightAt, searchLaw, cappedOutputWeight, hx]
    · simp only [bindLaw, PrimeHash.uniformLaw, searchLawAt, outputWeightAt, searchLaw,
        cappedOutputWeight, hx, ↓reduceIte, Fintype.card_fin, div_eq_mul_inv, one_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
        (fun j => Complex.normSq (run uniformSource (searchMark p) j (index x, 0))) cap]
      ring
  cases o with
  | some x => exact hsome x
  | none =>
    have hp := (bindLaw (PrimeHash.uniformLaw (Fin cap)) (fun j => searchLawAt p j.val)).weight_sum
    have hq := (searchLaw p cap).weight_sum
    rw [Fintype.sum_option] at hp hq
    simp_rw [hsome] at hp
    linarith

/-- The actual n-Hadamard circuit supplies the finite random iteration bits. -/
noncomputable def fairBitsLaw (w : ℕ) : Law (Fin (2 ^ w)) where
  weight x := Complex.normSq (uniformUnitary w (QuantumPreparation.ket 0) x)
  weight_nonneg x := Complex.normSq_nonneg _
  weight_sum := by
    change mass (uniformUnitary w (QuantumPreparation.ket 0)) = 1
    rw [QuantumPreparation.Unitary.mass_preserved, QuantumPreparation.ket_mass]

theorem fairBitsLaw_uniform (w : ℕ) : fairBitsLaw w = PrimeHash.uniformLaw (Fin (2 ^ w)) := by
  apply law_ext
  funext x
  simp only [fairBitsLaw, uniformUnitary_zero, PrimeHash.uniformLaw, Fintype.card_fin,
    Complex.normSq_inv, Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by positivity)]
  exact (one_div _).symm

/-- Exact bounded fair-bit generation, followed by the actual sampled iteration count. -/
theorem searchLaw_fairBits (p : X → Bool) (w : ℕ) :
    bindLaw (fairBitsLaw w) (fun j => searchLawAt p j.val) = searchLaw p (2 ^ w) := by
  rw [fairBitsLaw_uniform]
  exact searchLawAt_average p _

end PESS.SearchTrace
