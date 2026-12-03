import Historical.PaddedShort
import Historical.PaddedDenseAmplify
import Historical.ModularBranchLaw
import PESS.AlgorithmComposition

/-! One fixed finite experiment on a promised modular instance. Its control
flow sees the results of the short-relation tests and of the two trials.
The unknown true deficit occurs only in the proof. -/
namespace PESS.ModularBranchResult
open DenseBin DenseAlgorithmLaw PivotAccess PaperSimpleSampler
open ModularBranchLaw PaddedDense

noncomputable section
variable (ws : List ℕ) (q h₀ maxRadius Δ : ℕ)
variable (d : Fin (h₀+1) → ℕ)
variable (valid : ∀ i,d i≤((padded ws q).take i.val).length)

def high : Law (Option (Witness ws)) :=
  match hit : PaddedShort.scan ws q h₀ d with
  | some u => ModularBranchLaw.push ws q (pureLaw ()) (fun _ => some u)
  | none =>
    let z := padded ws q
    let B := fun i => (ConcreteDense.arms z h₀ d valid (PaddedShort.scan_none ws q h₀ d hit) i).flatPlan
    let k := ConcreteDense.samples z.length z.sum.size maxRadius h₀ Δ
    ModularBranchLaw.push ws q (trial ws q B k) (readResult ws q B k)

theorem high_success [NeZero q] (reduced : ∀ a∈ws,a<q) (hrange : h₀≤(padded ws q).length)
    (radii : ∀ i,d i≤maxRadius) (hΔ : 0<Δ) (deficit : Δ≤binaryExcess (residueWeights (q:=q) ws)) :
    (2:ℝ)/3 ≤ success (high ws q h₀ maxRadius Δ d valid) := by
  unfold high
  split
  next u hit =>
    have good := PaddedShort.scan_sound ws q h₀ d hit
    rw [ModularBranchLaw.push_pure_success ws q u good]
    norm_num
  next hit =>
    let z := padded ws q
    let tested := PaddedShort.scan_none ws q h₀ d hit
    let B := fun i => (ConcreteDense.arms z h₀ d valid tested i).flatPlan
    let k := ConcreteDense.samples z.length z.sum.size maxRadius h₀ Δ
    have H := bounded_modular_dense ws q h₀ maxRadius Δ reduced hrange d valid radii tested hΔ deficit
    exact (ModularBranchLaw.push_options_success ws q (trial ws q B k) (readResult ws q B k) rfl H.2).symm ▸ H.1

theorem high_invalid (u : Witness ws) (bad : ¬originalSolution ws q (raw u)) :
    (high ws q h₀ maxRadius Δ d valid).weight (some u)=0 := by
  unfold high
  split <;> apply ModularBranchLaw.push_invalid <;> assumption

/-- Try the small-deficit schedule first, then the dense branch after a failure.
The threshold and the two sets of block parameters are algorithm inputs. -/
def run (left right : List ℕ) (q lowRadius h₀ maxRadius Δ : ℕ) [NeZero q]
    (hlow : lowRadius≤left.length) (d : Fin (h₀+1) → ℕ)
    (valid : ∀ i,d i≤((padded (left++right) q).take i.val).length) :=
  QuantumUniformSolver.thenLaw (low left right q lowRadius hlow Δ)
    (high (left++right) q h₀ maxRadius Δ d valid)

theorem all_deficits (left right : List ℕ) (q lowRadius h₀ maxRadius Δ : ℕ) [NeZero q]
    (hlow : lowRadius≤left.length) (d : Fin (h₀+1) → ℕ)
    (valid : ∀ i,d i≤((padded (left++right) q).take i.val).length)
    (reduced : ∀ a∈left++right,a<q) (hq : q<2^(left++right).length)
    (hrange : h₀≤(padded (left++right) q).length) (radii : ∀ i,d i≤maxRadius) (hΔ : 0<Δ) :
    let E := run left right q lowRadius h₀ maxRadius Δ hlow d valid
    (2:ℝ)/3 ≤ success E ∧
      ∀ u, ¬originalSolution (left++right) q (raw u) → E.weight (some u)=0 := by
  dsimp only [run]
  constructor
  · rcases le_total (binaryExcess (residueWeights (q:=q) (left++right))) Δ with hs | hd
    · exact (low_success left right q lowRadius hlow Δ hq hs).trans (AlgorithmComposition.success_then_first ..)
    · exact (high_success (left++right) q h₀ maxRadius Δ d valid reduced hrange radii hΔ hd).trans
        (AlgorithmComposition.success_then_second ..)
  · apply QuantumUniformSolver.thenLaw_support
    · exact low_invalid left right q lowRadius hlow Δ
    · exact high_invalid (left++right) q h₀ maxRadius Δ d valid

end
end PESS.ModularBranchResult
