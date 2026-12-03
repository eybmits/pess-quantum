import Historical.IntegerHeadlineDense
import Historical.PaddedDenseAmplify

/-! Transfer the small-distance prefix bound to the actual binary-padded
integer population and the dense sampler's visible draw threshold. -/
namespace PESS.IntegerHeadlinePadding
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerHeadlineDense PaddedDense
open PivotAccess ResidueFamily PaperSimpleSampler PESSProof.Dictionary DenseBin ConcreteDense

/-- Padding increases the number of masks by at most twice the prefix length
plus two. The same polynomial multiplier as the large-distance branch suffices. -/
theorem padded_ratios (n q : ℕ) (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256 * 2^n * (2^budgetBits n)^2)
    (F : ℕ) (large : (2^budgetBits n)^2 ≤ F) :
    let m := (padded ws q).length
    (2^m)^2 ≤ 64^2 * (2*n+1)^2 * 2^n * F ∧
      (2^m)^2 * (2^budgetBits n)^2 ≤ 64^2 * (2*n+1)^4 * 2^n * F^2 := by
  have count := padded_count ws q
  rw [input_count] at count
  have coeff : (2*(ws.length+1))^2*256 ≤ 64^2*(2*n+1)^2 := calc
    _ = (32*(ws.length+1))^2 := by ring
    _ ≤ (64*(2*n+1))^2 := Nat.pow_le_pow_left (by omega) 2
    _ = _ := by ring
  have sqbound : (2^(padded ws q).length)^2 ≤ 64^2*(2*n+1)^2*2^n*(2^budgetBits n)^2 := calc
    _ ≤ (2*(ws.length+1)*2^ws.length)^2 := Nat.pow_le_pow_left count 2
    _ = (2*(ws.length+1))^2 * (2^ws.length)^2 := mul_pow ..
    _ ≤ (2*(ws.length+1))^2 * (256*2^n*(2^budgetBits n)^2) := Nat.mul_le_mul_left _ small.le
    _ = ((2*(ws.length+1))^2*256)*2^n*(2^budgetBits n)^2 := by ring
    _ ≤ _ := by gcongr
  refine ⟨sqbound.trans (Nat.mul_le_mul_left _ large), ?_⟩
  calc
    _ ≤ (64^2*(2*n+1)^2*2^n*(2^budgetBits n)^2)*(2^budgetBits n)^2 :=
      Nat.mul_le_mul_right _ sqbound
    _ = (64^2*(2*n+1)^2*2^n)*((2^budgetBits n)^2)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega : 0 < 2*n+1) (by decide : 2 ≤ 4))))
      (Nat.pow_le_pow_left large 2)

/-- The actual modular deficit dominates the threshold chosen using only
the original dimension and the padded length. This also guarantees enough
integer collisions after padding. -/
theorem padded_threshold (n q : ℕ) [NeZero q] (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256 * 2^n * (2^budgetBits n)^2)
    (reduced : ∀ a ∈ ws, a < q)
    (large : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) ws)) :
    let z := padded ws q
    threshold n z.length ≤ binaryExcess (residueWeights (q:=q) ws) ∧
      threshold n z.length ≤ IntegerHeadlineDense.excess z := by
  have ratios := padded_ratios n q ws len small _ large
  have ht := within_excess n (padded ws q).length _ ratios.1 ratios.2
  exact ⟨ht, ht.trans (modular_excess_le ws q reduced)⟩

/-- Success, projection to original prefix masks and the raw draw cap refer
to the same padded experiment. Positive short tests are handled before this arm. -/
theorem padded_run (n q : ℕ) [NeZero q] (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256 * 2^n * (2^budgetBits n)^2)
    (reduced : ∀ a ∈ ws, a < q)
    (large : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) ws))
    (tested : ∀ i, balancedTest ((padded ws q).take i.val) (radii n (padded ws q) i) = none) :
    let z := padded ws q
    let h := block n z.length
    let d := radii n z
    let k := samples z.length z.sum.size (h/9) h (threshold n z.length)
    ∃ valid : ∀ i, d i ≤ (z.take i.val).length,
      let B := fun i => (arms z h d valid tested i).flatPlan
      let E := trial ws q B k
      (2:ℝ)/3 ≤ DenseAlgorithmLaw.success E ∧
        (∀ h,E.weight (some h)≠0 → ∃ u,readResult ws q B k (some h)=some u ∧ originalSolution ws q u) ∧
        k ≤ trialCap n z.length z.sum.size := by
  let z := padded ws q
  let h := block n z.length
  have bound : h ≤ z.length := min_le_left ..
  have valid (i : Fin (h+1)) : radii n z i ≤ (z.take i.val).length := by
    have a := (radius_bounds i.val).1
    have b := i.isLt
    rw [List.length_take,min_eq_left (by omega)]
    dsimp only [radii]; omega
  have rad (i : Fin (h+1)) : radii n z i ≤ h/9 := by
    have a := (radius_bounds i.val).1
    have b := i.isLt
    dsimp only [radii]; omega
  have hx := (padded_threshold n q ws len small reduced large).1
  obtain ⟨hs,ok⟩ := bounded_modular_dense ws q h (h/9) (threshold n z.length)
    reduced bound _ valid rad tested (usable ..).1 hx
  exact ⟨valid,hs,ok,draw_cap ..⟩

end PESS.IntegerHeadlinePadding
