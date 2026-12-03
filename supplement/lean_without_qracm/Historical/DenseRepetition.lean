import Historical.ConcreteDenseSamples
import Historical.PivotAccessAmplify

/-! A fixed polynomial number of freshly reset dense trials suffices on the
same integer instance. Stopping histories certify the actual returned pair. -/
namespace PESS.ConcreteDense
open PaperBirthday ResidueFamily PivotAccess DenseBin DenseAlgorithmLaw DenseAlgorithmRejection
open ProbabilisticControl PrimeHash PESSProof.Dictionary

theorem repeat_mass {H : Type*} [Fintype H] (law : Law H) (ok : H → Prop) (b : ℕ) (hb : 0<b)
    (hit : 1/(b:ℝ) ≤ law.mass ok) : (2:ℝ)/3 ≤ success (cappedReject law ok (2*b)) := by
  let f := law.mass (fun h => ¬ok h)
  have nonneg : 0≤f := law.mass_nonneg _
  have eq : f=1-law.mass ok := mass_complement law ok
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have h := (div_le_iff₀ hb').mp hit
  have more : 2 ≤ (2*b:ℕ)*(1-f:ℝ) := by
    push_cast;rw [eq];linarith only [h]
  have pow := failure_power_bound nonneg (2*b)
  have combine := mul_le_mul_of_nonneg_left more (pow_nonneg nonneg (2*b))
  change (2:ℝ)/3 ≤ ∑ h,(cappedReject law ok (2*b)).weight (some h)
  rw [attempt_sum_some,capped_failure]
  rw [←eq]
  nlinarith only [pow,combine]

/-- All table/prime choices, samples, and repetition counts are fixed by
the input size, block parameters, and a lower bound on its deficit. -/
theorem bounded_dense (weights : List ℕ) (h₀ radius Δ : ℕ) (hrange : h₀≤weights.length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤(weights.take i.val).length) (radii : ∀ i,d i≤radius)
    (tested : ∀ i,balancedTest (weights.take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ (inputs weights).card - ((inputs weights).image (pivotKey weights)).card) :
    let B := fun i => (arms weights h₀ d valid tested i).flatPlan
    let k := samples weights.length weights.sum.size radius h₀ Δ
    let law := mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1))) (fun i => (B i).trialLaw k)
    let ok := fun h : Σ i,(B i).History k => (B h.1).validIn (inputs weights) k (pivotKey weights) h.2
    let b := 100*(1+hashLoss weights.length weights.sum.size)*(h₀+1)
    let E := cappedReject law ok (2*b)
    (2:ℝ)/3 ≤ success E ∧ ∀ h,E.weight (some h)≠0 → ok h := by
  dsimp only
  refine ⟨repeat_mass _ _ _ (by positivity) ?_,fun h nz => Classical.byContradiction (fun no => nz (capped_support _ _ _ h no))⟩
  have H := concrete_dense_samples weights h₀ radius Δ hrange d valid radii tested hΔ deficit
  apply le_trans _ H
  push_cast
  rw [div_div]
end PESS.ConcreteDense
