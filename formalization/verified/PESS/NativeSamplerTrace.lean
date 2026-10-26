module

public import PESS.NativeNumericSource
public import PESS.SearchTrace

@[expose] public section

/-!
# Fixed-ticket measurement laws of the native numerical sampler

The ticket and the measured residue occur in the same finite execution.
Averaging the literal capped ticket law is proved equal to the numerical
sampler law used by all subsequent retries and branch composition.
-/

namespace PESS.NativeSamplerTrace

open scoped BigOperators
open DenseBin DenseAlgorithmLaw QuantumAmplification QuantumExcessExecution

variable {m q : ℕ} [NeZero q] (d : Fin m → ℕ) (a : Fin m → ZMod q)

noncomputable def residueWeightAt (B j : ℕ) (r : ZMod q) : ℝ :=
  QuantumMeasuredCollision.nativeMeasuredWeight (NativeNumericSource.frequency d a B j) r

theorem residueWeightAt_nonneg (B j : ℕ) (r : ZMod q) :
    0 ≤ residueWeightAt d a B j r := by
  rw [residueWeightAt, QuantumMeasuredCollision.nativeMeasuredWeight_refines]
  exact QuantumPhaseBounds.decodedWeight_nonneg _ _

theorem residueWeightAt_sum (B j : ℕ) (hB : 0 < B) :
    (∑ r, residueWeightAt d a B j r) ≤ 1 := by
  simp only [residueWeightAt, QuantumMeasuredCollision.nativeMeasuredWeight_refines,
    QuantumPhaseBounds.decodedWeight_sum]
  rw [NativeNumericSource.frequency_correct d a B j hB]
  exact QuantumNumericSampler.frequency_mass_le_one d a B j

noncomputable def residueLawAt (B j : ℕ) (hB : 0 < B) : Law (Option (ZMod q)) where
  weight o := match o with
    | none => 1 - ∑ r, residueWeightAt d a B j r
    | some r => residueWeightAt d a B j r
  weight_nonneg o := by
    cases o with
    | none => exact sub_nonneg.mpr (residueWeightAt_sum d a B j hB)
    | some r => exact residueWeightAt_nonneg d a B j r
  weight_sum := by rw [Fintype.sum_option]; ring

noncomputable def ticketLaw (B : ℕ) : Law (Fin (naturalIterationCap B)) :=
  letI : NeZero (naturalIterationCap B) := ⟨by unfold naturalIterationCap; positivity⟩
  PrimeHash.uniformLaw _

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A) (he : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases he
  rfl

theorem residueLawAt_average (B : ℕ) (hB : 0 < B) :
    bindLaw (ticketLaw B) (fun j => residueLawAt d a B j.val hB) =
      NativeNumericSource.residueLaw d a B := by
  apply law_ext
  funext o
  have hsome (r : ZMod q) :
      (bindLaw (ticketLaw B) (fun j => residueLawAt d a B j.val hB)).weight (some r) =
        (NativeNumericSource.residueLaw d a B).weight (some r) := by
    simp only [bindLaw, ticketLaw, PrimeHash.uniformLaw, residueLawAt,
      NativeNumericSource.residueLaw, hB, ↓reduceDIte, Fintype.card_fin,
      NativeNumericSource.residueWeight, div_eq_mul_inv, one_mul, residueWeightAt]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j => QuantumMeasuredCollision.nativeMeasuredWeight (NativeNumericSource.frequency d a B j) r)
      (naturalIterationCap B)]
    ring
  cases o with
  | some r => exact hsome r
  | none =>
      have hp := (bindLaw (ticketLaw B) (fun j => residueLawAt d a B j.val hB)).weight_sum
      have hq := (NativeNumericSource.residueLaw d a B).weight_sum
      rw [Fintype.sum_option] at hp hq
      simp_rw [hsome] at hp
      linarith

end PESS.NativeSamplerTrace
