import Analysis.QRACMPreparedTables
import Analysis.QRACMRecovery

set_option maxRecDepth 3000

/-!
# Prepared-factor sampling followed by full-list recovery

Every successful measured residue is fed into the two-search recovery
routine on the same pair of half words. Validation reassembles the two
returned masks in the order of the original concatenated list.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl
open PaperWindowHalves ModularBranchLaw PivotAccess QRACMRecovery

noncomputable section

variable {b q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr d : ℕ)

def modularKey (p : Input left right) : ZMod q :=
  combined (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) p

omit [NeZero q] in
private theorem residue_eq (p : Input left right) (r : ZMod q) (hp : modularKey left right p = r) :
    natKey left right (masks left right p) % q = r.val := by
  have heq : ((natKey left right (masks left right p) : ℕ) : ZMod q) = r := by
    simpa [modularKey, combined, WindowCappedPivot.key, natKey, masks] using hp
  simpa only [ZMod.val_natCast] using congrArg ZMod.val heq

omit [NeZero q] in
private theorem recover_key (hd : d ≤ left.length) (r : ZMod q)
    (many : 2 ≤ ExcessFourier.multiplicity (modularKey left right) r) :
    (3 : ℝ) / 64 ≤ success (recoverOriginal left right d q hd r.val) := by
  obtain ⟨x, y, hne, hxr, hyr⟩ :=
    QuantumCollisionCorrectness.two_witnesses_of_multiplicity (modularKey left right) r many
  have h := recover_success left right d q hd r.val x y hne
    (residue_eq left right x r hxr) (residue_eq left right y r hyr)
  have preserves : success (recoverOriginal left right d q hd r.val) =
      success (recover left right d q hd r.val) := by
    apply ModularBranchLaw.push_options_success
    · rfl
    · intro xy nz
      exact ⟨_, rfl, ModularBranchLaw.mergePair_valid (recover_sound left right d q hd r.val xy nz)⟩
  rw [preserves]
  exact (by norm_num : (3 : ℝ) / 64 ≤ 997 / (16 * 1001)).trans h

private def afterResidue (hd : d ≤ left.length) : Option (ZMod q) → Law (Option (Witness (left++right)))
  | none => pureLaw none
  | some r => recoverOriginal left right d q hd r.val

def sampledRecovery (hd : d ≤ left.length) (sampler : Law (Option (ZMod q))) :
    Law (Option (Witness (left++right))) :=
  bindLaw sampler (afterResidue left right d hd)

theorem sampledRecovery_sound (hd : d ≤ left.length) (sampler : Law (Option (ZMod q)))
    (xy : Witness (left++right)) (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (sampledRecovery left right d hd sampler).weight (some xy) = 0 := by
  unfold sampledRecovery bindLaw
  apply Finset.sum_eq_zero
  intro o _
  cases o with
  | none => simp [afterResidue, pureLaw]
  | some r =>
    change _ * (recoverOriginal left right d q hd r.val).weight (some xy) = 0
    rw [recoverOriginal_sound left right d q hd r.val xy bad, mul_zero]

theorem sampledRecovery_bound (hd : d ≤ left.length) (sampler : Law (Option (ZMod q))) :
    (3 : ℝ) / 64 *
      (∑ r, if collision (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) r then
        sampler.weight (some r) else 0) ≤ success (sampledRecovery left right d hd sampler) := by
  rw [sampledRecovery, bind_success, Law.expect, Fintype.sum_option, Finset.mul_sum]
  have hn : success (afterResidue (q := q) left right d hd none) = 0 := by
    simp [afterResidue, pure_success]
  rw [hn, mul_zero, zero_add]
  apply Finset.sum_le_sum
  intro r _
  cases hc : collision (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) r with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mul_zero]
    exact mul_nonneg (sampler.weight_nonneg _) (success_nonneg _)
  | true =>
    simp only [ite_true, afterResidue]
    rw [mul_comm (3/64 : ℝ)]
    have hm : 2 ≤ ExcessFourier.multiplicity (modularKey (q := q) left right) r := by
      change 2 ≤ ExcessFourier.multiplicity
        (combined (WindowCappedPivot.key left q) (WindowCappedPivot.key right q)) r
      simpa [collision] using hc
    exact mul_le_mul_of_nonneg_left (recover_key left right d hd r hm) (sampler.weight_nonneg _)

/-- An attempt returns two validated subset masks on the original list. -/
def tableAttempt (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ) :
    Law (Option (Witness (left++right))) :=
  sampledRecovery left right d hd (tableSampler left right dl dr nl nr hl hr il ir B)

/-- Exact validation holds even for an incorrect surplus guess or bad tables. -/
theorem tableAttempt_sound (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ)
    (xy : Witness (left++right)) (bad : ¬PaddedDense.originalSolution (left++right) q (raw xy)) :
    (tableAttempt left right dl dr d nl nr hl hr hd il ir B).weight (some xy) = 0 :=
  sampledRecovery_sound left right d hd _ xy bad

/-- At the right scale, the measured sampler and recovery produce a
collision with constant probability on inputs with injective halves. -/
theorem tableAttempt_success (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length) (hd : d ≤ left.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q))
    (hell : 4 ≤ left.length+right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length+right.length)) (B : ℝ) (hB : 0 < B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) : ℝ)) :
    (297 : ℝ) / 64000 ≤ success (tableAttempt left right dl dr d nl nr hl hr hd il ir B) := by
  have h := tableSampler_success left right dl dr nl nr hl hr il ir hell hUV hQ B hB hF hGuess
  have hcont := sampledRecovery_bound left right d hd (tableSampler left right dl dr nl nr hl hr il ir B)
  have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3 / 64)
  unfold tableAttempt
  nlinarith only [hs,hcont]

end
end PESS.QRACMPrepared
