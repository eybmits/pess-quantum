import Analysis.FiniteAbelianCoefficients
import PESS.QuantumNumericSampler

/-! The finite-precision controlled rotations for the product-group sampler.
The integer guess controls the precision at every call to the preparation
and its inverse, including the calls inside amplification. -/
namespace PESS.FiniteAbelianNumericSource
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumStateMetric QuantumApproximateExecution
open FiniteAbelianCoefficients FiniteAbelianSampler
noncomputable section
open Classical
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)

def raw (p B : ℕ) (s : Group q) : RationalComplex.Number :=
  RationalComplex.scale (1/(4*(B:ℚ))) (FiniteAbelianCoefficients.coefficient q d a p s)

def entry (p B : ℕ) (χ : Dual (Group q)) : RationalComplex.Number :=
  NumericClipping.clip (raw q d a p B ((labels q).symm χ))

private theorem entry_safe (p B : ℕ) (χ : Dual (Group q)) :
    NumericClipping.normSquare (entry q d a p B χ) ≤ 4/9 := by
  unfold entry NumericClipping.clip
  split
  · assumption
  · norm_num [NumericClipping.normSquare,RationalComplex.zero]

theorem entry_error (p B : ℕ) (hp : 3 ≤ p) (hB : 0 < B) (hd : ∀ i, 0 < d i)
    (hM : Fintype.card (Group q) ≤ ∏ i, d i) (lo : surplus d a ≤ B) (χ : Dual (Group q)) :
    ‖RationalComplex.value (entry q d a p B χ) - amplitudes d a B χ‖ ≤ (1/2:ℝ)^p := by
  have E := coefficient_error q d a p ((labels q).symm χ) hd
  have lid : character q ((labels q).symm χ) = χ := (labels q).apply_symm_apply χ
  rw [lid] at E
  let z := FiniteAbelianSampler.coefficient d a χ / (4*(B:ℂ))
  have hz : amplitudes d a B χ = z :=
    (correct_amplitude d a B hB hM lo χ).trans (by rw [FiniteAbelianExcess.cancellation]; rfl)
  have he : ‖RationalComplex.value (raw q d a p B ((labels q).symm χ)) - z‖ ≤ (1/2:ℝ)^p := by
    unfold raw z
    rw [RationalComplex.value_scale]
    push_cast
    rw [show (1/(4*(B:ℂ))) * _ - _ / (4*(B:ℂ)) =
        (RationalComplex.value (FiniteAbelianCoefficients.coefficient q d a p ((labels q).symm χ)) -
        FiniteAbelianSampler.coefficient d a χ) / (4*(B:ℂ)) by ring]
    rw [norm_div,norm_mul,Complex.norm_natCast,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    apply (div_le_self _ _).trans E
    · exact norm_nonneg _
    · exact_mod_cast (show 1 ≤ 4*B by omega)
  have bound := QuantumExcessExecution.clip_normSq z
  change Complex.normSq (amplitudes d a B χ) ≤ 1/4 at bound
  rw [hz, Complex.normSq_eq_norm_sq] at bound
  rw [entry, NumericClipping.clip_inactive hp (show ‖z‖ ≤ 1/2 by nlinarith) he,hz]
  exact he

private instance groupOrder : NeZero (Fintype.card (Group q)) := ⟨Fintype.card_ne_zero⟩

private def enumeration : ZMod (Fintype.card (Group q)) ≃ Dual (Group q) :=
  Fintype.equivOfCardEq (by rw [ZMod.card,AddChar.card_eq])

/-- An exact uniform preparation on the finite character register. -/
def uniform := QuantumHadamard.reindex (enumeration q) QuantumQFT.inverseFourierUnitary
def start := enumeration q 0

theorem uniform_zero : uniform q (ket (start q)) =
    fun _ => (Real.sqrt (Fintype.card (Group q)) : ℂ)⁻¹ := by
  funext χ
  rw [uniform, QuantumHadamard.reindex_apply]
  have h : (fun x => ket (start q) (enumeration q x)) = ket 0 := by
    funext x; simp [start,ket,(enumeration q).injective.eq_iff]
  rw [h]
  change QuantumExcessExecution.inverseQFT (ket 0) _ = _
  simp [QuantumExcessExecution.inverseQFT,ZMod.dft_apply,ket,mul_ite]

private theorem bounded (B : ℕ) (χ : Dual (Group q)) : Complex.normSq (amplitudes d a B χ) ≤ 1 :=
  (QuantumExcessExecution.clip_normSq _).trans (by norm_num)

def ideal (B : ℕ) := QuantumSourceCircuit.prepare (uniform q) (amplitudes d a B) (bounded q d a B)

def prepared (p B : ℕ) := (QuantumHadamard.liftLeft (uniform q)).comp
  (QuantumNumericLoader.unitary p (entry q d a p B))

theorem ideal_zero (B : ℕ) :
    ideal q d a B (ket (start q,false)) = source d a B := by
  rw [ideal,QuantumSourceCircuit.prepare_from_uniform _ _ _ (uniform_zero q)]
  funext x
  cases h : x.2 <;> simp [source,h,AmplitudeLoading.remaining,div_eq_mul_inv]

theorem preparation_error (p B : ℕ) (hp : 3 ≤ p) (hB : 0 < B) (hd : ∀ i, 0 < d i)
    (hM : Fintype.card (Group q) ≤ ∏ i, d i) (lo : surplus d a ≤ B)
    (z : State (Dual (Group q) × Bool)) :
    ‖vector (prepared q d a p B z - ideal q d a B z)‖ ≤ 37*(1/2:ℝ)^p * ‖vector z‖ := by
  have ok (χ : Dual (Group q)) : ‖amplitudes d a B χ‖ ≤ 3/4 := by
    have H := QuantumExcessExecution.clip_normSq (FiniteAbelianSampler.coefficient d a χ / (4*(B:ℂ)))
    change Complex.normSq (amplitudes d a B χ) ≤ 1/4 at H
    rw [Complex.normSq_eq_norm_sq] at H
    nlinarith
  have H := QuantumNumericLoader.unitary_coefficient_error p (amplitudes d a B) (entry q d a p B) ok
    (entry_safe q d a p B) (entry_error q d a p B hp hB hd hM lo)
    (QuantumHadamard.liftLeft (uniform q) z)
  rwa [unitary_norm] at H

def precision (B : ℕ) := QuantumNumericSampler.precision B + 3

def amplified (B j : ℕ) : State (Dual (Group q) × Bool) :=
  execute (prepared q d a (precision B) B) (start q,false) flag (amplificationCode j) (ket (start q,false))

theorem amplified_mass (B j : ℕ) : mass (amplified q d a B j) = 1 := by
  rw [amplified,amplificationCode_executes]
  apply run_mass_normalized
  rw [Unitary.mass_preserved,ket_mass]

theorem amplified_error (B j : ℕ) (hj : j < QuantumExcessExecution.naturalIterationCap B)
    (hB : 0 < B) (hd : ∀ i, 0 < d i) (hM : Fintype.card (Group q) ≤ ∏ i, d i)
    (lo : surplus d a ≤ B) :
    2 * ‖vector (amplified q d a B j - run (source d a B) flag j)‖ ≤ 1/256 := by
  let p := precision B
  have hp : 3 ≤ p := by dsimp [p,precision]; omega
  have H := amplification_error (prepared q d a p B) (ideal q d a B) (start q,false) flag
    (37*(1/2:ℝ)^p) (by positivity) (preparation_error q d a p B hp hB hd hM lo) j
  rw [amplificationCode_executes (ideal q d a B),ideal_zero] at H
  change ‖vector (amplified q d a B j - run (source d a B) flag j)‖ ≤ _ at H
  have bound := QuantumNumericSampler.precision_error_budget B
  have it : 4*(j:ℝ)+1 ≤ 4*QuantumExcessExecution.naturalIterationCap B := by exact_mod_cast (show
    4*j+1 ≤ 4*QuantumExcessExecution.naturalIterationCap B by omega)
  dsimp only [p,precision] at H
  rw [pow_add] at H
  norm_num only [one_div,inv_pow, Nat.reducePow] at H
  have hn := mul_le_mul_of_nonneg_right it (show 0≤(1/2:ℝ)^QuantumNumericSampler.precision B by positivity)
  nlinarith

end
end PESS.FiniteAbelianNumericSource
