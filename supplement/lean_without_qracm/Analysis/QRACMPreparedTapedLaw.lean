import Analysis.QRACMPreparedTicketPhase

/-! Measured witness amplitudes of the actual controlled search schedule. -/
namespace PESS.QRACMPrepared

open QuantumAmplification WindowCappedHalves WindowCappedTables DenseAlgorithmTape
open SearchExecution SearchReindex
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1500000

private theorem tapeStep_scale {X : Type} [Fintype X] (source v : State X) (p : X → Bool) (a : ℂ) :
    step source p (a • v) = a • step source p v := by
  have h : phaseFlip p (a • v) = a • phaseFlip p v := by
    funext x
    cases e : p x <;> simp [e,phaseFlip]
  rw [step,h,sourceReflect_eq,overlap_smul_right]
  funext x
  simp [step,sourceReflect_eq]
  ring

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr t : ℕ)

/-- This input has native uniform search-index amplitudes. The ticket and
sector amplitudes can be arbitrary and even entangled with each other. -/
def tapedUniformInput (weight : Half q → Fin (searchCap (TapeAddress (q:=q) left right dl dr t)) → ℂ) :
    State (TapeSearch (q:=q) left right dl dr t) := fun x => weight x.1 x.2.1 * uniformSource x.2.2

theorem paddedTapeStages_run [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (rank : TapeRank (q:=q) left right dl dr t) (seeds : Tape (Seeds left right dl dr) t)
    (hl : dl≤left.length) (hr : dr≤right.length) (k : ℕ)
    (weight : Half q → Fin (searchCap (TapeAddress (q:=q) left right dl dr t)) → ℂ)
    (x : TapeSearch (q:=q) left right dl dr t) :
    paddedTapeStages left right dl dr t rank seeds k (tapedUniformInput left right dl dr t weight) x =
      weight x.1 x.2.1 * run uniformSource (markWith rank (fun a =>
        (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (x.1,a)).isSome)) (min k x.2.1.val) x.2.2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [paddedTapeStages,paddedTapeStage_correct left right dl dr t rank seeds k hl hr (wordName 1) (wordName 1)]
    by_cases h : k<x.2.1.val
    · have hslice : (fun a : SearchBasis (TapeAddress (q:=q) left right dl dr t) =>
          paddedTapeStages left right dl dr t rank seeds k (tapedUniformInput left right dl dr t weight)
            (x.1,x.2.1,a)) = weight x.1 x.2.1 • run uniformSource
          (markWith rank (fun a => (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (x.1,a)).isSome)) k := by
        funext a
        rw [ih,min_eq_left h.le]
        rfl
      rw [ite_eq_left h,hslice,tapeStep_scale,min_eq_left (by omega : k+1≤x.2.1.val)]
      rfl
    · rw [ite_eq_right h,ih,min_eq_right (by omega : x.2.1.val≤k),min_eq_right (by omega : x.2.1.val≤k+1)]

/-- On every recognized witness, the actual padded search matches the
analyzed search amplitude even though the physical ordering is mixed radix. -/
theorem nativeTapeStages_witness [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length)
    (weight : Half q → Fin (searchCap (TapeAddress (q:=q) left right dl dr t)) → ℂ)
    (sector : Half q) (j : Fin (searchCap (TapeAddress (q:=q) left right dl dr t)))
    (a : TapeAddress (q:=q) left right dl dr t) :
    let rank := tapeAddressOrder (q:=q) left right dl dr t
    let k := searchCap (TapeAddress (q:=q) left right dl dr t)
    nativeTapeStages left right dl dr t rank seeds k (tapedUniformInput left right dl dr t weight)
      (sector,j,(indexWith rank a,0)) = weight sector j * run uniformSource
        (searchMark (fun x => (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (sector,x)).isSome))
        j.val (index a,0) := by
  dsimp only
  rw [nativeTapeStages_correct left right dl dr t _ seeds _ (Nat.le_refl _),
    paddedTapeStages_run left right dl dr t _ _ hl hr,min_eq_right j.isLt.le,runWith_refines]


/-- The probability of a checked output in one coherent ticket search. -/
def nativeTapeSuccess [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (sector : Half q) : ℝ :=
  let rank := tapeAddressOrder (q:=q) left right dl dr t
  let k := searchCap (TapeAddress (q:=q) left right dl dr t)
  let input := tapedUniformInput left right dl dr t (fun _ _ => ((Real.sqrt k):ℂ)⁻¹)
  let output := nativeTapeStages left right dl dr t rank seeds k input
  ∑ a : TapeAddress (q:=q) left right dl dr t, if (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (sector,a)).isSome
    then ∑ j : Fin k, Complex.normSq (output (sector,j,(indexWith rank a,0))) else 0

theorem nativeTapeSuccess_eq [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (sector : Half q) :
    nativeTapeSuccess left right dl dr t seeds sector = ∑ a : TapeAddress (q:=q) left right dl dr t,
      outputWeight (fun x => (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (sector,x)).isSome) a := by
  let k := searchCap (TapeAddress (q:=q) left right dl dr t)
  have norm : Complex.normSq ((Real.sqrt k:ℂ)⁻¹) = (k:ℝ)⁻¹ := by
    rw [Complex.normSq_inv,Complex.normSq_ofReal,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  unfold nativeTapeSuccess
  dsimp only
  dsimp only [k] at norm
  simp_rw [nativeTapeStages_witness left right dl dr t seeds hl hr,Complex.normSq_mul,norm,←div_eq_inv_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold outputWeight cappedOutputWeight
  rw [←Fin.sum_univ_eq_sum_range]
  split <;> simp [Finset.sum_div]

/-- One complete scheduled search returns a checked address with probability
at least a quarter whenever the fixed retained tape covers the sector. -/
theorem nativeTapeSuccess_lower [Nonempty (TapeAddress (q:=q) left right dl dr t)]
    (seeds : Tape (Seeds left right dl dr) t) (hl : dl≤left.length) (hr : dr≤right.length) (sector : Half q)
    (cover : ∃ a : TapeAddress (q:=q) left right dl dr t,
      (tapedCheck left right dl dr t seeds (wordName 1) (wordName 1) (sector,a)).isSome) :
    (1:ℝ)/4 ≤ nativeTapeSuccess left right dl dr t seeds sector := by
  rw [nativeTapeSuccess_eq left right dl dr t seeds hl hr sector]
  exact search_success _ cover

end
end PESS.QRACMPrepared
