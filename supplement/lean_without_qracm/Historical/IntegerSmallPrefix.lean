import Analysis.IntegerStructure
import Historical.IntegerSmallPadded
import Historical.ModularOriginalMasks
import Historical.IntegerHeadlinePadding
import Historical.IntegerHeadlineSampler

/-! Fixed clipped excess schedule followed, on failure, by the dense trial on
binary padding. Only visible prefix and input lengths choose either threshold. -/
namespace PESS.IntegerSmallPrefix
open IntegerHeadlineThreshold IntegerHeadlineBudget IntegerHeadlineDense DenseBin DenseAlgorithmLaw
open PaperSimpleSampler PivotAccess ModularBranchLaw PaddedDense

variable (n q : ℕ) [NeZero q]

private theorem radius_le (h : ℕ) : radius h ≤ h := by have := (radius_bounds h).1; omega

noncomputable def joinedRun (l r : List ℕ) : Law (Option (Witness (l++r))) :=
  QuantumUniformSolver.thenLaw
    (low l r q (radius l.length) (radius_le _) (2^block n (l++r).length))
    (IntegerSmallPadded.run n q (l++r))

theorem joined_correct (l r : List ℕ) (reduced : ∀ a∈l++r,a<q) (hq : q<2^(l++r).length)
    (len : (l++r).length≤n) (small : (2^(l++r).length)^2 < 256*2^n*(2^budgetBits n)^2) :
    (2:ℝ)/3 ≤ success (joinedRun n q l r) ∧ ∀ u, ¬originalSolution (l++r) q (raw u) →
      (joinedRun n q l r).weight (some u)=0 := by
  constructor
  · by_cases e : binaryExcess (residueWeights (q:=q) (l++r)) ≤ 2^(2*budgetBits n)
    · have H := (IntegerHeadlineSampler.capped_branch l r (radius l.length) (budgetBits n)
        (radius_le _) hq (Or.inr e)).1
      apply le_trans _ (AlgorithmComposition.success_then_first ..)
      rwa [low_success_eq]
    · have hi : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) (l++r)) := by
        rw [←pow_mul,Nat.mul_comm]; exact le_of_not_ge e
      exact (IntegerSmallPadded.correct n q (l++r) len small reduced hi).trans
        (AlgorithmComposition.success_then_second ..)
  · apply QuantumUniformSolver.thenLaw_support
    · exact low_invalid l r q _ _ _
    · exact IntegerSmallPadded.invalid n q (l++r)

/-- All indices that occur in this run refer to the original modular-key
coordinates, even when the ordinary residue preprocessing shortens the list. -/
noncomputable def prefixRun {m : ℕ} (a : Fin m → ℕ) (hq : q<2^m) :
    Law (Option (Finset (Fin m) × Finset (Fin m))) :=
  let xs := ModularOriginalMasks.words q (fun i => (a i:ℤ))
  let hm := (PaperModular.prefix_bounds (NeZero.pos q) hq).1
  AlgorithmComposition.push (joinedRun n q (xs.take (block n xs.length)) (xs.drop (block n xs.length)))
    (fun u => (ModularOriginalMasks.indexSet hm (raw u).1,ModularOriginalMasks.indexSet hm (raw u).2))

theorem prefix_correct {m : ℕ} (a : Fin m → ℕ) (hq : q<2^m) (hmn : m≤n)
    (small : (2^m)^2 < 256*2^n*(2^budgetBits n)^2) :
    (2:ℝ)/3 ≤ success (prefixRun n q a hq) ∧ ∀ u,
      ¬(u.1≠u.2 ∧ IntegerStructure.value a u.1 % q = IntegerStructure.value a u.2 % q) →
      (prefixRun n q a hq).weight (some u)=0 := by
  let xs := ModularOriginalMasks.words q (fun i => (a i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have lr : l++r=xs := List.take_append_drop ..
  obtain ⟨hm,hql,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (a i:ℤ)) (NeZero.pos q) hq
  have bound : (2^(l++r).length)^2 < 256*2^n*(2^budgetBits n)^2 := by
    rw [lr]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hm) 2) small
  obtain ⟨hs,hv⟩ := joined_correct n q l r (lr ▸ red) (lr ▸ hql) (lr ▸ hm.trans hmn) bound
  constructor
  · rw [prefixRun,AlgorithmComposition.push_success]; exact hs
  · apply AlgorithmComposition.push_support _ _ (fun u => originalSolution (l++r) q (raw u)) _ hv
    intro u h
    have same (ab : Mask × Mask) : originalSolution (l++r) q ab → originalSolution xs q ab := by rw [lr]; exact id
    obtain ⟨ne,eq⟩ := ModularOriginalMasks.signed_solution (fun i => (a i:ℤ)) hq (raw u) (same _ h)
    refine ⟨ne,?_⟩
    apply (ZMod.natCast_eq_natCast_iff' ..).mp
    simpa only [IntegerStructure.value,Nat.cast_sum,Int.cast_natCast] using eq
end PESS.IntegerSmallPrefix
