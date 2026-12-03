module

public import PESS.CompactWordPredicate

@[expose] public section

/-!
# Actual compact word predicates in both quantum witness searches

Every padded index and tag is covered. The second search excludes the
measured first right witness by comparing its explicit mixed-radix rank.
The resulting fixed-iteration amplitudes and complete capped pair law are
identical to the compact witness law used by the numerical solver.
-/

namespace PESS.CompactWordSearch

open scoped BigOperators
open CarryCore CompactBoxSplit CompactWordPredicate QuantumCompactSampler
open QuantumAmplification SearchExecution DenseBin DenseAlgorithmLaw

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (i : Fin m) (h : ℕ) (hh : 0 < h)
variable [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h)) (target : ZMod q)

def excludedRanks (excluded : Option (Right d i h)) : Option ℕ :=
  excluded.map (fun x => (CompactRightRank.rank d i h x).val)

def domainPredicate (excluded : Option (Right d i h)) (x : Right d i h) : Bool :=
  (capturedRecover (split d a i h hh) ModularBoxSchedule.code table target x).isSome &&
    !(excluded.map (fun y => decide (x = y))).getD false

def compiledMark (excluded : Option (Right d i h)) (z : SearchBasis (Right d i h)) : Bool :=
  (((code d a i h table target (excludedRanks d i h excluded)).code.eval
    (inputs (CompactWordWidth.width (q := q) d i h table.data.size) z.1.val z.2.val))
    (code d a i h table target (excludedRanks d i h excluded)).result).getLsbD 0

theorem marker_rank (excluded : Option (Right d i h)) (x : Right d i h) (t : ℕ) :
    marker d a i h table target (excludedRanks d i h excluded)
      (CompactRightRank.rank d i h x).val t =
      (domainPredicate d a i h hh table target excluded x && decide (t = 0)) := by
  rw [marker, CompactWordKey.accepts_rank d a i h hh]
  simp only [(CompactRightRank.rank d i h x).isLt, decide_true, Bool.true_and]
  cases excluded with
  | none => simp [excludedRanks, domainPredicate, Bool.and_comm]
  | some y =>
      have he : ((CompactRightRank.rank d i h x).val = (CompactRightRank.rank d i h y).val) ↔ x = y := by
        constructor
        · intro hv
          exact (CompactRightRank.rank d i h).injective (Fin.ext hv)
        · rintro rfl
          rfl
      simp [excludedRanks, domainPredicate, he, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

theorem marker_eq (excluded : Option (Right d i h)) (z : SearchBasis (Right d i h)) :
    marker d a i h table target (excludedRanks d i h excluded) z.1.val z.2.val =
      SearchReindex.markWith (CompactRightRank.rank d i h)
        (domainPredicate d a i h hh table target excluded) z := by
  rw [SearchReindex.markWith]
  split_ifs with hz
  · let x := (CompactRightRank.rank d i h).symm ⟨z.1.val, hz⟩
    have hx : (CompactRightRank.rank d i h x).val = z.1.val := by simp [x]
    have ht : (z.2.val = 0) ↔ z.2 = 0 := by
      constructor
      · intro hv
        apply Fin.ext
        simpa only [Fin.val_zero] using hv
      · rintro he
        rw [he]
        rfl
    have he := marker_rank d a i h hh table target excluded x z.2.val
    simpa only [hx, ht] using he
  · simp [marker, hz]

/-- All branches, including unused padded coordinates, use the exact supplied decoder. -/
theorem compiledMark_eq (hd : ∀ j, 1 ≤ d j) (excluded : Option (Right d i h)) :
    compiledMark d a i h table target excluded =
      SearchReindex.markWith (CompactRightRank.rank d i h)
        (domainPredicate d a i h hh table target excluded) := by
  funext z
  rw [compiledMark, code_output d a hd]
  · exact marker_eq d a i h hh table target excluded z
  · exact z.1.isLt.trans_le (searchDimension_bounds (X := Right d i h)).2.le
  · exact z.2.isLt
  · intro e he
    simp only [excludedRanks, Option.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact (CompactRightRank.rank d i h x).isLt

theorem domainPredicate_first : domainPredicate d a i h hh table target none =
    firstPredicate (fun x => (capturedRecover (split d a i h hh)
      ModularBoxSchedule.code table target x).isSome) true := by
  funext x
  simp [domainPredicate, firstPredicate]

theorem domainPredicate_second (first : Right d i h) :
    domainPredicate d a i h hh table target (some first) =
      secondPredicate (fun x => (capturedRecover (split d a i h hh)
        ModularBoxSchedule.code table target x).isSome) true first := by
  funext x
  simp [domainPredicate, secondPredicate]

/-- Equality at every fixed iteration count, before averaging the fair-bit ticket. -/
theorem run_refines (hd : ∀ j, 1 ≤ d j) (excluded : Option (Right d i h))
    (iterations : ℕ) (x : Right d i h) :
    run uniformSource (compiledMark d a i h table target excluded) iterations
      (SearchReindex.indexWith (CompactRightRank.rank d i h) x, 0) =
    run uniformSource (searchMark (domainPredicate d a i h hh table target excluded))
      iterations (index x, 0) := by
  rw [compiledMark_eq d a i h hh table target hd excluded]
  exact SearchReindex.runWith_refines _ _ _ _

noncomputable def cappedWeight (excluded : Option (Right d i h)) (x : Right d i h) : ℝ :=
  if domainPredicate d a i h hh table target excluded x then
    (∑ j ∈ Finset.range (searchCap (Right d i h)),
      Complex.normSq (run uniformSource (compiledMark d a i h table target excluded) j
        (SearchReindex.indexWith (CompactRightRank.rank d i h) x, 0))) / searchCap (Right d i h)
  else 0

theorem cappedWeight_refines (hd : ∀ j, 1 ≤ d j) (excluded : Option (Right d i h)) (x : Right d i h) :
    cappedWeight d a i h hh table target excluded x =
      outputWeight (domainPredicate d a i h hh table target excluded) x := by
  simp only [cappedWeight, outputWeight, cappedOutputWeight, run_refines d a i h hh table target hd]

noncomputable def pairWeight (x y : Right d i h) : ℝ :=
  cappedWeight d a i h hh table target none x * cappedWeight d a i h hh table target (some x) y

theorem pairWeight_refines (hd : ∀ j, 1 ≤ d j) (x y : Right d i h) :
    pairWeight d a i h hh table target x y =
      SearchExecution.pairWeight (fun t => (capturedRecover (split d a i h hh)
        ModularBoxSchedule.code table target t).isSome) true x y := by
  rw [pairWeight, cappedWeight_refines d a i h hh table target hd,
    cappedWeight_refines d a i h hh table target hd, domainPredicate_first, domainPredicate_second]
  rfl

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

private theorem law_ext {X : Type*} [Fintype X] (p q : Law X) (he : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases he
  rfl

theorem pairLaw_refines (hd : ∀ j, 1 ≤ d j) : pairLaw d a i h hh table target hd =
    capturedRightPairLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  apply law_ext
  funext o
  cases o <;> simp only [pairLaw, capturedRightPairLaw, pairWeight_refines d a i h hh table target hd]

noncomputable def targetLaw (hd : ∀ j, 1 ≤ d j) : Law (Option (DigitBox d × DigitBox d)) :=
  mapLaw (pairLaw d a i h hh table target hd)
    (fun o => o.bind (fun xy => capturedRecoverPair (split d a i h hh)
      ModularBoxSchedule.code table target xy.1 xy.2))

/-- The whole measured two-search compact witness law now comes from the concrete word program. -/
theorem targetLaw_refines (hd : ∀ j, 1 ≤ d j) : targetLaw d a i h hh table target hd =
    capturedTargetLaw (split d a i h hh) ModularBoxSchedule.code table target := by
  rw [targetLaw, pairLaw_refines]
  rfl

end PESS.CompactWordSearch
