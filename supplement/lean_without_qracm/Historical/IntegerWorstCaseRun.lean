import Historical.IntegerFiniteRun
import Historical.IntegerLargeRun
import Historical.IntegerSmallRun

/-! Uniform output semantics for the integer headline result, including the finite
base case. The two comparisons that select the branch use only the given weights. -/
namespace PESS.IntegerWorstCaseRun
open IntegerStructure IntegerSmallRun DenseBin DenseAlgorithmLaw

abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)
def Collision {n : ℕ} (a : Fin n → ℕ) (z : Pair n) : Prop :=
  z.1 ≠ z.2 ∧ value a z.1 = value a z.2

noncomputable def run {n : ℕ} (a : Fin n → ℕ) (hp : total a + 1 < 2^n) : Law (Option (Pair n)) :=
  if hn : 32 ≤ n then
    if hs : Small a then IntegerSmallRun.run a hp hn hs else IntegerLargeRun.run a
  else pureLaw (IntegerFiniteRun.output a)

/-- On every promised original input the same scheduled experiment succeeds
with probability at least 2/3, and all invalid pairs have probability zero. -/
theorem correct {n : ℕ} (a : Fin n → ℕ) (hp : total a + 1 < 2^n) :
    (2:ℝ)/3 ≤ success (run a hp) ∧
      ∀ z, ¬ Collision a z → (run a hp).weight (some z) = 0 := by
  unfold run
  split
  next hn =>
    split
    next hs => exact IntegerSmallRun.run_correct a hp hn hs
    next hs =>
      refine ⟨IntegerLargeRun.run_success a hp (lt_of_not_ge hs),?_⟩
      intro z bad
      exact Classical.byContradiction fun pos => bad (IntegerLargeRun.run_sound a z pos)
  next =>
    obtain ⟨z,found,ne,eq⟩ := IntegerFiniteRun.output_correct a hp
    rw [found]
    refine ⟨by rw [pure_success]; norm_num,?_⟩
    intro y bad
    have h : z ≠ y := fun he => bad (he ▸ And.intro ne eq)
    simp [pureLaw,h]

end PESS.IntegerWorstCaseRun
