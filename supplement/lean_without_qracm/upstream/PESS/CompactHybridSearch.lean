module

public import PESS.CompactHybridPhase
public import PESS.TableWordSearch

@[expose] public section

/-! Full compact witness output law using the executed hybrid predicate phase. -/

namespace PESS.CompactHybridSearch

open scoped BigOperators
open CarryCore CompactBoxSplit QuantumAmplification SearchExecution DenseBin DenseAlgorithmLaw
open QuantumCompactSampler

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) (hh : 0 < h)
variable [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

noncomputable def cappedWeight (excluded : Option (Right d i h)) (x : Right d i h) : ℝ :=
  if CompactWordSearch.domainPredicate d a i h hh table target excluded x then
    (∑ j ∈ Finset.range (searchCap (Right d i h)),
      Complex.normSq (TableWordSearch.runWith (CompactHybridPhase.phase d a i h table target excluded) j
        (SearchReindex.indexWith (CompactRightRank.rank d i h) x, 0))) / searchCap (Right d i h)
  else 0

theorem cappedWeight_refines (hd : ∀ j, 1 ≤ d j) (excluded : Option (Right d i h)) (x : Right d i h) :
    cappedWeight d a i h hh table target excluded x =
      CompactWordSearch.cappedWeight d a i h hh table target excluded x := by
  have hr (j : ℕ) :
      TableWordSearch.runWith (CompactHybridPhase.phase d a i h table target excluded) j =
      run uniformSource (CompactWordSearch.compiledMark d a i h table target excluded) j := by
    rw [TableWordSearch.runWith_eq _ _ (CompactHybridPhase.phase_correct d a i h table target hd hh excluded)]
    rw [CompactWordSearch.compiledMark_eq d a i h hh table target hd excluded]
  simp only [cappedWeight, CompactWordSearch.cappedWeight, hr]

noncomputable def pairWeight (x y : Right d i h) : ℝ :=
  cappedWeight d a i h hh table target none x * cappedWeight d a i h hh table target (some x) y

theorem pairWeight_refines (hd : ∀ j, 1 ≤ d j) (x y : Right d i h) :
    pairWeight d a i h hh table target x y =
      SearchExecution.pairWeight (fun t => (capturedRecover (split d a i h hh)
        ModularBoxSchedule.code table target t).isSome) true x y := by
  rw [pairWeight, cappedWeight_refines d a i h hh table target hd,
    cappedWeight_refines d a i h hh table target hd]
  exact CompactWordSearch.pairWeight_refines d a i h hh table target hd x y

noncomputable def pairLaw (hd : ∀ j, 1 ≤ d j) : Law (Option (Right d i h × Right d i h)) where
  weight o := match o with
    | none => 1 - ∑ x, ∑ y, pairWeight d a i h hh table target x y
    | some xy => pairWeight d a i h hh table target xy.1 xy.2
  weight_nonneg o := by
    cases o with
    | none =>
        simp only [pairWeight_refines d a i h hh table target hd]
        exact sub_nonneg.mpr (SearchExecution.pairWeight_sum_le_one _ _)
    | some xy =>
        simp only [pairWeight_refines d a i h hh table target hd]
        exact SearchExecution.pairWeight_nonneg _ _ _ _
  weight_sum := by rw [Fintype.sum_option, Fintype.sum_prod_type]; ring

theorem pairLaw_refines (hd : ∀ j, 1 ≤ d j) : pairLaw d a i h hh table target hd =
    capturedRightPairLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  apply DenseAlgorithmTape.law_eq_of_expect
  intro f
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro o ho
  cases o <;> simp only [pairLaw, capturedRightPairLaw, pairWeight_refines d a i h hh table target hd]

noncomputable def targetLaw (hd : ∀ j, 1 ≤ d j) : Law (Option (DigitBox d × DigitBox d)) :=
  mapLaw (pairLaw d a i h hh table target hd)
    (fun o => o.bind (fun xy => capturedRecoverPair (split d a i h hh)
      ModularBoxSchedule.code table target xy.1 xy.2))

/-- Complete law substitution for the actual hybrid phase at every compact witness call. -/
theorem targetLaw_refines (hd : ∀ j, 1 ≤ d j) : targetLaw d a i h hh table target hd =
    capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  rw [targetLaw, pairLaw_refines]
  rfl

end PESS.CompactHybridSearch
