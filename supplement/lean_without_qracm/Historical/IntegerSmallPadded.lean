import Historical.IntegerDenseRun
import Historical.IntegerHeadlinePadding
import Historical.ModularBranchLaw

/-! The padded fallback uses the same sorted integer birthday routine as
the dense integer branch. A returned pair is decoded to original masks. -/
namespace PESS.IntegerSmallPadded
open IntegerStructure IntegerHeadlineBudget IntegerHeadlineDense
open DenseBin DenseAlgorithmLaw ModularBranchLaw PaddedDense PivotAccess PaperSimpleSampler

private def unpack (ws : List ℕ) (q : ℕ) (u : IntegerDenseRun.Pair (padded ws q).length) :
    Option (Mask × Mask) :=
  some (originalPair ws.length (List.ofFn (fun i => decide (i∈u.1)),List.ofFn (fun i => decide (i∈u.2))))

noncomputable def run (n q : ℕ) (ws : List ℕ) : Law (Option (Witness ws)) :=
  push ws q (IntegerDenseRun.run n (padded ws q)) (fun o => o.bind (unpack ws q))

theorem correct (n q : ℕ) [NeZero q] (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256*2^n*(2^budgetBits n)^2)
    (reduced : ∀ a∈ws,a<q)
    (large : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) ws)) :
    (2:ℝ)/3 ≤ success (run n q ws) := by
  let z := padded ws q
  have hx := large.trans (modular_excess_le ws q reduced)
  obtain ⟨f,g⟩ := IntegerHeadlinePadding.padded_ratios n q ws len small _ hx
  have hs := IntegerDenseRun.run_success n z f g
  unfold run
  rw [push_option_success]
  · exact hs
  · intro u nz
    obtain ⟨ne,eq⟩ := IntegerDenseRun.run_sound n z u nz
    obtain ⟨hx,hy,neq,key⟩ := IntegerHeadlineMasks.encode_collision z u.1 u.2 ne eq
    exact ⟨_,rfl,project ws q (NeZero.pos q) _ _ hx hy neq key⟩

theorem invalid (n q : ℕ) (ws : List ℕ) (u : Witness ws)
    (bad : ¬originalSolution ws q (raw u)) : (run n q ws).weight (some u)=0 :=
  push_invalid _ _ _ _ _ bad

end PESS.IntegerSmallPadded
