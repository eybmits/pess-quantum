import Historical.PaddedDense
import Historical.DenseRepetition

/-! Fresh repetitions of the modular high-deficit trial, with a single
readout on the original subset masks. -/
namespace PESS.PaddedDense
open PivotAccess ResidueFamily ConcreteDense DenseBin PaperBirthday
open PESSProof.Dictionary DenseAlgorithmLaw DenseAlgorithmRejection PaperSimpleSampler

def inverseBound (ws : List ℕ) (q h₀ : ℕ) :=
  let z := padded ws q
  100*(1+hashLoss z.length z.sum.size)*(h₀+1)

noncomputable def trial {h₀ : ℕ} (ws : List ℕ) (q : ℕ) (B : Fin (h₀+1) → DensePlan Mask)
    (k : ℕ) : Law (Option (Σ i, (B i).History k)) :=
  cappedReject (historyLaw B k) (fun h => (output ws q B k h).isSome) (2*inverseBound ws q h₀)

def readResult {h₀ : ℕ} (ws : List ℕ) (q : ℕ) (B : Fin (h₀+1) → DensePlan Mask) (k : ℕ)
    (h : Option (Σ i, (B i).History k)) : Option (Mask × Mask) :=
  h.bind (output ws q B k)

theorem readResult_sound {h₀ : ℕ} (ws : List ℕ) (q : ℕ) (B : Fin (h₀+1) → DensePlan Mask)
    (k : ℕ) {h : Option (Σ i, (B i).History k)} {u : Mask × Mask}
    (found : readResult ws q B k h=some u) : originalSolution ws q u := by
  obtain ⟨a,_,ha⟩ := Option.bind_eq_some_iff.mp found
  exact output_sound ws q B k a ha

/-- Bounded-error output on the original masked instance at a certified
positive deficit lower bound. The finite law and its original-mask decoder
are the same named objects as in the two returned conclusions. -/
theorem bounded_modular_dense (ws : List ℕ) (q h₀ maxRadius Δ : ℕ) [NeZero q]
    (reduced : ∀ a∈ws,a<q) (hrange : h₀≤(padded ws q).length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤((padded ws q).take i.val).length)
    (radii : ∀ i,d i≤maxRadius)
    (tested : ∀ i,balancedTest ((padded ws q).take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ binaryExcess (residueWeights (q:=q) ws)) :
    let z := padded ws q
    let B := fun i => (arms z h₀ d valid tested i).flatPlan
    let k := samples z.length z.sum.size maxRadius h₀ Δ
    let E := trial ws q B k
    (2:ℝ)/3 ≤ success E ∧
      ∀ h,E.weight (some h)≠0 → ∃ u,readResult ws q B k (some h)=some u ∧ originalSolution ws q u := by
  let z := padded ws q
  let B := fun i => (arms z h₀ d valid tested i).flatPlan
  let k := samples z.length z.sum.size maxRadius h₀ Δ
  let b := inverseBound ws q h₀
  let ok := fun h => (output ws q B k h).isSome = true
  have H := modular_dense_samples ws q h₀ maxRadius Δ reduced hrange d valid radii tested hΔ deficit
  have bound : 1/(b:ℝ) ≤ (historyLaw B k).mass ok := by
    apply le_trans _ (H.trans <| DenseAlgorithmSampling.mass_mono (historyLaw B k) _ ok ?_)
    · dsimp only [b,inverseBound,z]; push_cast; rw [div_div]
    · rintro h ⟨u,h,_⟩
      exact Option.isSome_iff_exists.mpr ⟨u,h⟩
  refine ⟨repeat_mass _ ok b (by dsimp [b,inverseBound]; positivity) bound,?_⟩
  intro h nz
  have yes : ok h := Classical.byContradiction fun no => nz (capped_support _ ok (2*b) h no)
  obtain ⟨u,hh⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨u,hh,output_sound ws q B k h hh⟩

end PESS.PaddedDense
