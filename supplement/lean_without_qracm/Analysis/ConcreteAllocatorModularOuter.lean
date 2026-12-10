import Analysis.ConcreteAllocatorOriginalSpace
import ModularWorstCase

/-! The signed prefix schedule preserves the recorded ordinary peak across
its measured phase, optional dense fallback and original-index decoding. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure PaperModular
open DenseBin DenseAlgorithmLaw Polynomial IntegerHeadlineBudget IntegerHeadlineThreshold ModularWorkBudget

noncomputable section
open Classical
set_option maxHeartbeats 55000
set_option maxRecDepth 3500

theorem modular_outer_words {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) (M : ℕ)
    (lo : ModularWorstCase.MeasuredPhase (ambient (prefixLength q)))
    (hi : ModularWorstCase.DensePhase (ambient (prefixLength q)))
    (lowMem : ∀ q [NeZero q] l r fits len split small red, WordsBound (lo q l r fits len split small red).exec M)
    (denseMem : ∀ q ws len fit red, WordsBound (hi q ws len fit red).exec M) :
    WordsBound (ModularWorstCase.runWith q a hp lo hi) M := by
  let xs := ModularOriginalMasks.words q a
  let m := prefixLength q
  let v := ambient m
  let h := block v xs.length
  let l := (ModularPrefixWork.prepare q a).1.1
  let r := (ModularPrefixWork.prepare q a).1.2
  have parts : (l,r) = (xs.take h,xs.drop h) := by
    simpa only [h,xs,ModularOriginalMasks.words_length,m,v] using (ModularPrefixWork.prepare_spec q a).1
  have left : l = xs.take h := congrArg Prod.fst parts
  have right : r = xs.drop h := congrArg Prod.snd parts
  have lr : l++r=xs := by rw [left,right,List.take_append_drop]
  have size : (l++r).length=m := lr ▸ ModularOriginalMasks.words_length q a
  have add : l.length+r.length=xs.length := by simpa only [List.length_append] using congrArg List.length lr
  have split : l.length=min (l.length+r.length) (2*budgetBits v) := by
    rw [add,left]; exact List.length_take.trans (min_eq_left (min_le_left ..))
  obtain ⟨_,fit,_,red⟩ := ModularOriginalMasks.reduced_prefix a (NeZero.pos q) hp
  have len : (l++r).length ≤ v := size ▸ length_le m
  have scope : (2^(l.length+r.length))^2 < 256*2^v*(2^budgetBits v)^2 := by
    simpa only [←List.length_append,size] using population_small m
  let low := lo q l r (lr ▸ fit) len split scope (lr ▸ red)
  let high := hi q (l++r) len (lr ▸ fit) (lr ▸ red)
  let decode (w : ModularBranchLaw.Witness (l++r)) : ModularWorstCase.Pair n :=
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    ((ModularPrefixWork.decode hm w.1.val).1,(ModularPrefixWork.decode hm w.2.val).1)
  change WordsBound (((low.exec.followed high.exec).mapped (Option.map decode)).prepend []
    {classicalOps := ModularPrefixWork.charge q a}) M
  apply WordsBound.prepend
  · exact Nat.zero_le _
  · apply WordsBound.mapped
    exact WordsBound.followed _ _ (by exact lowMem q l r _ _ _ _ _) (by exact denseMem q (l++r) _ _ _)

theorem modular_outer_output {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (lo : ModularWorstCase.MeasuredPhase (ambient (prefixLength q)))
    (hi : ModularWorstCase.DensePhase (ambient (prefixLength q))) :
    (ModularWorstCase.runWith q a hp lo hi).output = (ModularWorstCase.run q a hp).output := by
  unfold ModularWorstCase.runWith ModularWorstCase.run
  rw [Phase.output,Phase.output]

theorem modular_outer_work {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (lo : ModularWorstCase.MeasuredPhase (ambient (prefixLength q)))
    (hi : ModularWorstCase.DensePhase (ambient (prefixLength q))) :
    (ModularWorstCase.runWith q a hp lo hi).WorkBound
      (((ModularWorstCase.timePolynomial.eval (prefixLength q):ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25)) := by
  unfold ModularWorstCase.runWith
  intro history
  apply (Phase.work _ history).trans
  exact scaled_work ModularWorstCase.phasePolynomial q (NeZero.pos q)

theorem modular_outer_quantum {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (lo : ModularWorstCase.MeasuredPhase (ambient (prefixLength q)))
    (hi : ModularWorstCase.DensePhase (ambient (prefixLength q))) :
    ∀ history : (ModularWorstCase.runWith q a hp lo hi).History,
      ((ModularWorstCase.runWith q a hp lo hi).usage history).activeBits≤
        IntegerQuantumRun.bitPolynomial.eval (ambient (prefixLength q)) ∧
      ((ModularWorstCase.runWith q a hp lo hi).usage history).tableReads=0 := by
  unfold ModularWorstCase.runWith
  exact Phase.quantum _

end
end PESS.ConcreteAllocatorTrackedWorkspace
