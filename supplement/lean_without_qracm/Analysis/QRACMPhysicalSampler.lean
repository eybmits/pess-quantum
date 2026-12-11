import Analysis.QRACMPhysicalAmplification
import Analysis.QRACMTotalAttempt

/-! The exact measured law of the amplified joint sampler at every queried scale. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation QuantumCleanCircuit
open ModularBranchLaw DenseBin DenseAlgorithmLaw DenseAlgorithmTape WindowCappedPivot WindowCappedTables WindowCappedHalves
open PaperWindowSearchCircuit PaperWindowTickets PaperWindowRecovery PaperWindowErasure PaperWindowValidated
open PaperWindowHalves QuantumHadamard
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private local instance physicalSamplerBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)
variable (hl : dl ≤ left.length) (hr : dr ≤ right.length)
variable [NeZero (left.length+right.length)]
variable (hq : q ≤ 2^(left.length+right.length)) (t : RoundedSeeds left right dl dr) (B : ℕ)

local notation "n₀" => (left.length+right.length)
local notation "ell₀" => (n₀+2)
local notation "k₀" => (3*ell₀)
local notation "r₀" => (n₀+25)
local notation "p₀" => (factorPrecision n₀)
local notation "m₀" => coherentTimeBits n₀ k₀
local notation "copies₀" => (20*(ell₀+1))
local notation "cap₀" => preparedCap (Fintype.card (Word right))

/-- The state on which the native binary readout acts. The layout
performs the selector reset after the flag amplification and retains
the Fourier, word and trial spectators. -/
def jointReadoutInput (j : ℕ) :=
  let v := jointNativeCleanSource (q:=q) left right dl dr (n₀+1) m₀ n₀ r₀ ell₀
  let U := jointPreparedInitialized left right dl dr (n₀+1) copies₀ n₀ m₀ n₀ r₀ t hl hr hq
    p₀ (r₀+(n₀+3)) B
  run (U v) (fun x => x.1.2.2) j ∘ loadedColumn left right dl dr (n₀+1) ell₀ n₀ r₀ k₀ p₀

theorem jointReadoutInput_eq (j : ℕ) :
    jointReadoutInput left right dl dr hl hr hq t B j =
      run (rotatedFrequency left right p₀ r₀ B
        (paddedNativeForward n₀ k₀ (recoveredInput left right dl dr hq t))) flag j := by
  unfold recoveredInput
  rw [dite_eq_left (And.intro hl (And.intro hr (NeZero.ne n₀)))]
  funext x
  unfold jointReadoutInput
  simp only [Function.comp_apply]
  rw [jointAmplification_eq_embed left right dl dr (n₀+1) ell₀ n₀ r₀ hq t hl hr k₀ p₀ B j,
    embedState_apply _ (loadedColumn_injective left right dl dr (n₀+1) ell₀ n₀ r₀ k₀ p₀)]

/-- Use the genuine readout probabilities on every stopping ticket,
including the failure outcome. -/
def jointWeight (out : Option (ZMod q)) : ℝ :=
  let probability (z : ZMod q) :=
    (∑ j ∈ Finset.range cap₀,
      nativeReadoutWeight (readoutBits q) (jointReadoutInput left right dl dr hl hr hq t B j) z) / cap₀
  match out with
  | none => 1 - ∑ z, probability z
  | some z => probability z

theorem jointWeight_eq :
    jointWeight left right dl dr hl hr hq t B =
      (paddedAnglePerSeed left right dl dr hq t B).weight := by
  funext out
  cases out <;> simp only [jointWeight,jointReadoutInput_eq] <;> rfl

def jointPerSeed : Law (Option (ZMod q)) where
  weight := jointWeight left right dl dr hl hr hq t B
  weight_nonneg := by
    rw [jointWeight_eq]
    exact (paddedAnglePerSeed left right dl dr hq t B).weight_nonneg
  weight_sum := by
    rw [jointWeight_eq]
    exact (paddedAnglePerSeed left right dl dr hq t B).weight_sum

theorem jointPerSeed_eq :
    jointPerSeed left right dl dr hl hr hq t B = paddedAnglePerSeed left right dl dr hq t B := by
  apply law_eq_of_expect
  intro f
  simp only [Law.expect,jointPerSeed,jointWeight_eq]

def jointSampler : Law (Option (ZMod q)) :=
  bindLaw (QRACMNativeTableSeed.tape left right dl dr hl hr (n₀+1))
    (fun tape => jointPerSeed left right dl dr hl hr hq tape B)

/-- The native tape mixture, joint amplification and native readout give
the exact modular controller law without an injectivity or guess promise. -/
theorem jointSampler_eq :
    jointSampler left right (QRACMTotalAttempt.radius left) (QRACMTotalAttempt.radius right)
      (Nat.div_le_self _ _) (Nat.div_le_self _ _) hq B = QRACMTotalAttempt.sampler left right q B := by
  unfold QRACMTotalAttempt.sampler
  rw [dite_eq_left hq]
  unfold jointSampler paddedAngleSampler
  apply congrArg (bindLaw _)
  funext tape
  exact jointPerSeed_eq left right _ _ _ _ hq tape B

end
end PESS.QRACMPrepared
