import Analysis.QRACMPreparedPaddedFourierUnitary
import Analysis.QRACMPreparedCoherentAngles

/-! Use the reversible padded Fourier word in the measured dyadic-angle
attempt, retaining the exact sampler law and its verified constant. -/
namespace PESS.QRACMPrepared

open QuantumAmplification DenseBin DenseAlgorithmLaw
open WindowCappedPivot WindowCappedTables WindowCappedHalves WindowCappedCoverage
open ModularBranchLaw

noncomputable section

set_option maxHeartbeats 1500000

private local instance paddedSamplerBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

/-- The probability proof's exact law, now using the same padded Fourier
word whose inverse is defined on the entire padded frame. -/
def paddedAnglePerSeed (hq : q ≤ 2 ^ (left.length + right.length))
    (t : RoundedSeeds left right dl dr) (B : ℕ) : Law (Option (ZMod q)) :=
  let ell := left.length + right.length
  let a := key left q
  let b := key right q
  let nl := wordName (ws:=left) ell
  let nr := wordName (ws:=right) ell
  let rl := readAt (lread left right dl dr q) t
  let rr := readAt (rread left right dl dr q) t
  let v := beforeForward a b nl nr rl rr (ell+2)
  let source := paddedNativeForward ell (3*(ell+2)) v
  have hn : mass source = 1 := by
    dsimp only [source]
    rw [paddedNativeForward_eq ell _ hq,forwardPrepared_mass ell _ hq]
    exact beforeForward_mass a b nl nr rl rr
      (wordName_injective left ell (by dsimp only [ell]; omega))
      (wordName_injective right ell (by dsimp only [ell]; omega)) (ell+2)
  rotatedNativeLaw left right B source hn (Fintype.card (Word right))

theorem paddedAnglePerSeed_eq (hq : q ≤ 2 ^ (left.length + right.length))
    (t : RoundedSeeds left right dl dr) (B : ℕ) :
    paddedAnglePerSeed (q:=q) left right dl dr hq t B = coherentAnglePerSeed left right dl dr hq t B := by
  unfold paddedAnglePerSeed coherentAnglePerSeed
  simp only [paddedNativeForward_eq _ _ hq]

def paddedAngleSampler (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) : Law (Option (ZMod q)) :=
  bindLaw (QRACMNativeTableSeed.tape left right dl dr hl hr (left.length+right.length+1))
    (fun t => paddedAnglePerSeed left right dl dr hq t B)

theorem paddedAngleSampler_eq (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) :
    paddedAngleSampler (q:=q) left right dl dr hl hr hq B = coherentAngleSampler left right dl dr hl hr hq B := by
  unfold paddedAngleSampler coherentAngleSampler
  simp only [paddedAnglePerSeed_eq]

def paddedAngleAttempt (hl : dl ≤ left.length) (hr : dr ≤ right.length) (d : ℕ) (hd : d≤left.length)
    (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) : Law (Option (Witness (left++right))) :=
  sampledRecovery (q:=q) left right d hd (paddedAngleSampler left right dl dr hl hr hq B)

theorem paddedAngleAttempt_eq (hl : dl ≤ left.length) (hr : dr ≤ right.length) (d : ℕ)
    (hd : d≤left.length) (hq : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) :
    paddedAngleAttempt (q:=q) left right dl dr hl hr d hd hq B =
      coherentAngleAttempt left right dl dr d hl hr hd hq B := by
  unfold paddedAngleAttempt coherentAngleAttempt
  rw [paddedAngleSampler_eq]


/-- The measured physical-Fourier wrapper retains the verified explicit
success constant at the covered excess scale. -/
theorem paddedAngleAttempt_success (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (d : ℕ) (hd : d≤left.length) (il : Function.Injective (key left q)) (ir : Function.Injective (key right q))
    (hell : 4 ≤ left.length + right.length) (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℕ) (hB : 0 < B)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right)) ≤ B)
    (hGuess : B ≤ 2 * ExcessProfile.excess (ExcessFourier.multiplicity (modularKey (q:=q) left right))) :
    (29403 : ℝ) / 12800000 ≤ success (paddedAngleAttempt (q:=q) left right dl dr hl hr d hd hQ B) := by
  rw [paddedAngleAttempt_eq]
  exact coherentAngleAttempt_success left right dl dr d hl hr hd il ir hell hUV hQ B hB hF hGuess

end
end PESS.QRACMPrepared
