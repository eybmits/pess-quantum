module

public import PESS.CompactBoxSplit
public import PESS.QuantumCompactSampler
public import PESS.SearchReindex

@[expose] public section

/-!
# Explicit compact right-domain coordinates and the complete witness law

The search register is decoded by mixed-radix quotient and remainder.  Its
canonical finite enumeration is used only to prove equality with the
previously analyzed law.  Every capped first and second search, including
the excluded first witness, has the same output distribution.
-/

namespace PESS.CompactRightRank

open scoped BigOperators
open CarryCore KernelDomain KernelStructure CompactBoxSplit DenseBin DenseAlgorithmLaw
open QuantumCompactSampler SearchExecution QuantumAmplification

variable {m : ℕ}

/-- The implemented ranker is the literal mixed-radix equivalence. -/
def rank (d : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    Right d i h ≃ Fin (Fintype.card (Right d i h)) :=
  (MixedRadix.rankEquiv (rightRadix d i h)).trans
    (finCongr (PESS.KernelDomain.digitBox_card (rightRadix d i h)).symm)

/-- One decoded coordinate, using two natural-number arithmetic operations. -/
def digit (d : Fin m → ℕ) (i : Fin m) (h r : ℕ) (j : Fin m) : ℕ :=
  r / place (rightRadix d i h) j % rightRadix d i h j

theorem rank_symm_digit (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (r : Fin (Fintype.card (Right d i h))) (j : Fin m) :
    ((rank d i h).symm r).val j = digit d i h r.val j := by
  change (r.val / (∏ k : Fin j.val, rightRadix d i h (Fin.castLE j.isLt.le k))) %
    rightRadix d i h j = _
  rw [MixedRadix.prefix_product]
  rfl

theorem digit_rank (d : Fin m → ℕ) (i : Fin m) (h : ℕ)
    (r : Right d i h) (j : Fin m) :
    digit d i h (rank d i h r).val j = r.val j := by
  rw [← rank_symm_digit, Equiv.symm_apply_apply]

section ExplicitSearch
variable {X : Type*} [Fintype X] [Nonempty X]

/-- A finite uniform mixture of the actually reindexed fixed-iteration runs. -/
noncomputable def cappedWeight (e : X ≃ Fin (Fintype.card X)) (p : X → Bool)
    (cap : ℕ) (x : X) : ℝ :=
  (∑ j ∈ Finset.range cap, SearchReindex.outputWeightWith e p j x) / cap

theorem cappedWeight_refines (e : X ≃ Fin (Fintype.card X)) (p : X → Bool)
    (cap : ℕ) (x : X) : cappedWeight e p cap x = cappedOutputWeight p cap x := by
  simp only [cappedWeight, SearchReindex.outputWeightWith_refines,
    SearchTrace.outputWeightAt, cappedOutputWeight]
  cases hp : p x <;> simp [hp, Finset.sum_div]

noncomputable def pairWeightWith [DecidableEq X]
    (e : X ≃ Fin (Fintype.card X)) (p : X → Bool) (x y : X) : ℝ :=
  cappedWeight e (firstPredicate p true) (searchCap X) x *
    cappedWeight e (secondPredicate p true x) (searchCap X) y

theorem pairWeightWith_refines [DecidableEq X]
    (e : X ≃ Fin (Fintype.card X)) (p : X → Bool) (x y : X) :
    pairWeightWith e p x y = pairWeight p true x y := by
  simp only [pairWeightWith, cappedWeight_refines, pairWeight, outputWeight]

end ExplicitSearch

variable {q : ℕ} [NeZero q]

noncomputable def rightPairLaw (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
    (code : ZMod q → ℤ) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) : Law (Option (Right d i h × Right d i h)) where
  weight o := match o with
    | none => 1 - ∑ r, ∑ s, pairWeightWith (rank d i h)
        (fun t => (capturedRecover (split d a i h hh) code table target t).isSome) r s
    | some rs => pairWeightWith (rank d i h)
        (fun t => (capturedRecover (split d a i h hh) code table target t).isSome) rs.1 rs.2
  weight_nonneg o := by
    cases o with
    | none =>
        simp only [pairWeightWith_refines]
        exact sub_nonneg.mpr (pairWeight_sum_le_one _ _)
    | some rs =>
        simp only [pairWeightWith_refines]
        exact pairWeight_nonneg _ _ _ _
  weight_sum := by rw [Fintype.sum_option, Fintype.sum_prod_type]; ring

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A)
    (he : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases he
  rfl

theorem rightPairLaw_refines (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
    (code : ZMod q → ℤ) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) :
    rightPairLaw d a i h hh code table target =
      capturedRightPairLaw (split d a i h hh) code table target := by
  have he : (rightPairLaw d a i h hh code table target).weight =
      (capturedRightPairLaw (split d a i h hh) code table target).weight := by
    funext o
    cases o <;> simp only [rightPairLaw, capturedRightPairLaw, pairWeightWith_refines]
  exact law_ext _ _ he

/-- Full compact output law using the explicit arithmetic ranker for both searches. -/
noncomputable def targetLaw (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
    (code : ZMod q → ℤ) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) : Law (Option (DigitBox d × DigitBox d)) :=
  mapLaw (rightPairLaw d a i h hh code table target)
    (fun o => o.bind (fun rs =>
      capturedRecoverPair (split d a i h hh) code table target rs.1 rs.2))

theorem targetLaw_refines (d : Fin m → ℕ) (a : Fin m → ZMod q)
    (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
    (code : ZMod q → ℤ) (table : SortedDictionary.Prepared (LowDigits d i h))
    (target : ZMod q) : targetLaw d a i h hh code table target =
      capturedTargetLaw (split d a i h hh) code table target := by
  rw [targetLaw, rightPairLaw_refines]
  rfl

end PESS.CompactRightRank
