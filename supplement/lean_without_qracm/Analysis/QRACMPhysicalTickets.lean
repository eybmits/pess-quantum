import Analysis.QRACMPhysicalSampler
import Analysis.QRACMRankExecution

/-! The averaged measurement is the law of an explicit native rank
followed by its own number of amplification rounds and one readout. -/
namespace PESS.QRACMPrepared
open QuantumAmplification QuantumPreparation DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open WindowCappedPivot WindowCappedTables ModularBranchLaw
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private local instance drawBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

private theorem residue_ext {X : Type} [Fintype X] (a b : Law (Option X))
    (h : ∀ x, a.weight (some x) = b.weight (some x)) : a = b := by
  apply law_eq_of_weights
  funext x
  cases x with
  | some x => exact h x
  | none =>
    have u := a.weight_sum
    have v := b.weight_sum
    rw [Fintype.sum_option] at u v
    simp_rw [h] at u
    exact add_right_cancel (u.trans v.symm)

variable {q : ℕ} [NeZero q] {W : Type} [Fintype W]

theorem one_readout (v : State (WithFlag q W)) (h : mass v = 1) (m : ℕ) (x : ZMod q) :
    (nativeSampleLaw m v 1 h (by decide)).weight (some x) = nativeReadoutWeight m v x := by
  simp [nativeSampleLaw,nativeAverage,run]

theorem rank_average (L : ℕ) [NeZero L] (a : Fin L → Law (Option (ZMod q)))
    (f : ℕ → ℝ) (x : ZMod q) (h : ∀ j, (a j).weight (some x) = f j.val) :
    (bindLaw (QRACMNativeRanks.law L) a).weight (some x) = (∑ j ∈ Finset.range L, f j) / L := by
  simp only [bindLaw,QRACMNativeRanks.law,QRACMNativeRanks.weight_uniform,h,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range f L]
  ring

variable (l r : List ℕ) [NeZero (l.length+r.length)]
variable (small : q<2^(l.length+r.length))
local notation "n₀" => (l.length+r.length)
local notation "d₁" => (l.length/10)
local notation "d₂" => (r.length/10)
variable (t : RoundedSeeds l r (l.length/10) (r.length/10)) (B : ℕ)
local notation "v₀" => jointReadoutInput l r d₁ d₂ (Nat.div_le_self ..) (Nat.div_le_self ..) small.le t B

def outerCap (r : List ℕ) := preparedCap (Fintype.card (Word r))

instance outerCap_pos (r : List ℕ) : NeZero (outerCap r) := ⟨(preparedCap_pos _).ne'⟩

theorem outerCap_eq : outerCap r = preparedCap (2^r.length) := by
  rw [outerCap,count_words]

theorem readout_mass (j : ℕ) : mass (v₀ j) = 1 := by
  rw [jointReadoutInput_eq]
  apply run_mass_normalized
  rw [rotatedFrequency_mass,paddedNativeForward_eq _ _ small.le,forwardPrepared_mass _ _ small.le]
  exact recoveredInput_mass ..

def ticketLaw (j : Fin (outerCap r)) : Law (Option (ZMod q)) :=
  nativeSampleLaw (readoutBits q) (v₀ j.val) 1 (readout_mass l r small t B j.val) (by decide)

theorem ticketLaw_output :
    bindLaw (QRACMNativeRanks.law (outerCap r)) (ticketLaw l r small t B) =
      jointPerSeed l r d₁ d₂ (Nat.div_le_self ..) (Nat.div_le_self ..) small.le t B := by
  apply residue_ext
  intro x
  exact rank_average (outerCap r) (ticketLaw l r small t B)
    (fun j => nativeReadoutWeight (readoutBits q) (v₀ j) x) x
    (fun j => one_readout _ _ _ _)

end
end PESS.QRACMPrepared
