import Historical.PaddedDenseExcess

/-! Finite high-deficit modular branch. All records exposed to a caller
contain masks for the original coordinates, even though the birthday
scanner itself runs on an augmented list of integer weights. -/
namespace PESS.PaddedDense
open PivotAccess ResidueFamily PESSProof.Integer ConcreteDense
open PESSProof.Dictionary DenseBin PaperBirthday PrimeHash PaperSimpleSampler

instance (ws : List ℕ) (q : ℕ) (u : Mask × Mask) : Decidable (originalSolution ws q u) := by
  unfold originalSolution
  infer_instance

def checkedProject (ws : List ℕ) (q : ℕ) (ab : Mask × Mask) : Option (Mask × Mask) :=
  let u := originalPair ws.length ab
  if originalSolution ws q u then some u else none

noncomputable def historyLaw {h₀ : ℕ} (B : Fin (h₀+1) → DensePlan Mask) (k : ℕ) :
    Law (Σ i, (B i).History k) :=
  mixedTrial (fun i => (B i).History k) (uniformLaw (Fin (h₀+1))) (fun i => (B i).trialLaw k)

def output {h₀ : ℕ} (ws : List ℕ) (q : ℕ) (B : Fin (h₀+1) → DensePlan Mask) (k : ℕ)
    (h : Σ i, (B i).History k) : Option (Mask × Mask) :=
  ((B h.1).run k (pivotKey (padded ws q)) h.2).bind (checkedProject ws q)

theorem output_sound {h₀ : ℕ} (ws : List ℕ) (q : ℕ) (B : Fin (h₀+1) → DensePlan Mask)
    (k : ℕ) (h : Σ i, (B i).History k) {u : Mask × Mask} (hu : output ws q B k h=some u) :
    originalSolution ws q u := by
  obtain ⟨ab,_,he⟩ := Option.bind_eq_some_iff.mp hu
  dsimp only [checkedProject] at he
  split at he
  · next hv => exact Option.some.inj he ▸ hv
  · contradiction

/-- The deficit premise is the native modular positive-fiber excess, for
the original input's residues. Targets, dictionaries and the integer sample
count are all concrete. A returned record is a pair of distinct masks of
length ws.length with equal original subset sum modulo q. -/
theorem modular_dense_samples (ws : List ℕ) (q h₀ maxRadius Δ : ℕ) [NeZero q]
    (reduced : ∀ a∈ws,a<q) (hrange : h₀≤(padded ws q).length)
    (d : Fin (h₀+1) → ℕ) (valid : ∀ i,d i≤((padded ws q).take i.val).length)
    (radii : ∀ i,d i≤maxRadius)
    (tested : ∀ i,balancedTest ((padded ws q).take i.val) (d i)=none)
    (hΔ : 0<Δ) (deficit : Δ ≤ binaryExcess (residueWeights (q:=q) ws)) :
    let z := padded ws q
    let B := fun i => (arms z h₀ d valid tested i).flatPlan
    let k := samples z.length z.sum.size maxRadius h₀ Δ
    1/(100*(1+(hashLoss z.length z.sum.size:ℝ)))/((h₀:ℝ)+1) ≤
      (historyLaw B k).mass (fun h =>
        ∃ u,output ws q B k h=some u ∧ originalSolution ws q u) := by
  let z := padded ws q
  let B := fun i => (arms z h₀ d valid tested i).flatPlan
  let k := samples z.length z.sum.size maxRadius h₀ Δ
  have hf := deficit.trans (modular_excess_le ws q reduced)
  have ht := concrete_dense_samples z h₀ maxRadius Δ hrange d valid radii tested hΔ hf
  apply ht.trans
  apply DenseAlgorithmSampling.mass_mono
  rintro h ⟨ab,run,al,bl,ne,e⟩
  have hp := project ws q (Nat.pos_of_ne_zero (NeZero.ne q)) ab.1 ab.2 al bl ne e
  exact ⟨originalPair ws.length ab, by
    change (((B h.1).run k (pivotKey z) h.2).bind (checkedProject ws q))=_
    rw [run,Option.bind_some]
    simp [checkedProject,hp], hp⟩

end PESS.PaddedDense
