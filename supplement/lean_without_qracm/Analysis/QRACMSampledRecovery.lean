import Analysis.QRACMRecovery
import PESS.DenseAlgorithmLaw

/-! Compose the native excess sampler with measured QRACM recovery.
The native sampler here is the existing sampler of Theorem 2.2. The
prepared-factor sampler of Lemma 5.1 is not needed for these probability
statements. -/
namespace PESS.QRACMSampledRecovery

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver
open PaperSimpleSampler PivotAccess QRACMRecovery ModularBranchLaw

noncomputable section

variable (ws os : List ℕ) (d q : ℕ) [NeZero q]

abbrev ResidueKey :=
  ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2)
    (residueWeights (q:=q) (ws++os))

private def afterMeasurement (hd : d≤ws.length) :
    Option (ZMod q) → Law (Option (Witness (ws++os)))
  | none => failLaw
  | some r => recoverOriginal ws os d q hd r.val

/-- Continue with recovery on the actually measured residue. An absent
measurement stops the attempt without a witness. -/
def compose (hd : d≤ws.length) (sampler : Law (Option (ZMod q))) :
    Law (Option (Witness (ws++os))) :=
  bindLaw sampler (afterMeasurement ws os d q hd)

theorem compose_sound (hd : d≤ws.length) (sampler : Law (Option (ZMod q)))
    (xy : Witness (ws++os)) (bad : ¬PaddedDense.originalSolution (ws++os) q (raw xy)) :
    (compose ws os d q hd sampler).weight (some xy) = 0 := by
  unfold compose bindLaw
  apply Finset.sum_eq_zero
  intro o _
  cases o with
  | none => change sampler.weight none * 0 = 0; exact mul_zero _
  | some r =>
    change sampler.weight (some r) * (recoverOriginal ws os d q hd r.val).weight (some xy) = 0
    rw [recoverOriginal_sound ws os d q hd r.val xy bad, mul_zero]

/-- Every part of the sampler's probability mass supported on a residue
with at least two representations contributes to successful recovery. -/
theorem compose_bound (hd : d≤ws.length) (sampler : Law (Option (ZMod q))) :
    (3/64:ℝ) * (∑ r : ZMod q,
      if 2 ≤ ExcessFourier.multiplicity (ResidueKey ws os q) r then sampler.weight (some r) else 0)
      ≤ success (compose ws os d q hd sampler) := by
  classical
  rw [compose,bind_success,Law.expect,Fintype.sum_option]
  have noMeasurement : success (afterMeasurement ws os d q hd none) = 0 := by
    simp [afterMeasurement,success,failLaw]
  rw [noMeasurement,mul_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases many : 2 ≤ ExcessFourier.multiplicity (ResidueKey ws os q) r
  · rw [ite_eq_left many,mul_comm (3/64:ℝ)]
    exact mul_le_mul_of_nonneg_left (recoverOriginal_success ws os d q hd r many)
      (sampler.weight_nonneg _)
  · rw [ite_eq_right many,mul_zero]
    exact mul_nonneg (sampler.weight_nonneg _) (success_nonneg _)

/-- The native sampler supplies the residue distribution of each attempt. -/
def attempt (hd : d≤ws.length) (B : ℕ) (hB : 0<B) : Law (Option (Witness (ws++os))) :=
  compose ws os d q hd ((NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
    (residueWeights (q:=q) (ws++os)) B hB).output)

theorem attempt_success (hd : d≤ws.length) (hq : q<2^(ws++os).length)
    (B : ℕ) (hB : 0<B)
    (lo : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ B)
    (hi : B ≤ 2*binaryExcess (residueWeights (q:=q) (ws++os))) :
    (3:ℝ)/2048 ≤ success (attempt ws os d q hd B hB) := by
  have H := (correct_guess (residueWeights (q:=q) (ws++os)) hq B hB lo hi).1
  unfold attempt
  calc
    _ = (3/64:ℝ)*(1/32) := by norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤3/64)).trans
      (compose_bound ws os d q hd _)

def arm (hd : d≤ws.length) (B : ℕ) : Law (Option (Witness (ws++os))) :=
  if hB : 0<B then retryLaw (attempt ws os d q hd B hB) 1366 else failLaw

private theorem arm_sound (hd : d≤ws.length) (B : ℕ) (xy : Witness (ws++os))
    (bad : ¬PaddedDense.originalSolution (ws++os) q (raw xy)) :
    (arm ws os d q hd B).weight (some xy) = 0 := by
  unfold arm
  split
  · apply retry_preserves_support _ (fun z => PaddedDense.originalSolution (ws++os) q (raw z))
    · intro z hz
      exact compose_sound ws os d q hd _ z hz
    · exact bad
  · rfl

/-- Try each scale, with a fixed number of fresh attempts at each. -/
def run (hd : d≤ws.length) : List ℕ → Law (Option (Witness (ws++os)))
  | [] => failLaw
  | B::bs => thenLaw (arm ws os d q hd B) (run hd bs)

private theorem run_failure (hd : d≤ws.length) (bs : List ℕ) (B : ℕ) (mem : B ∈ bs) :
    (run ws os d q hd bs).weight none ≤ (arm ws os d q hd B).weight none := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact thenLaw_failure_le_first ..
    · exact (thenLaw_failure_le_second ..).trans (ih mem)

theorem run_sound (hd : d≤ws.length) (bs : List ℕ) (xy : Witness (ws++os))
    (bad : ¬PaddedDense.originalSolution (ws++os) q (raw xy)) :
    (run ws os d q hd bs).weight (some xy) = 0 := by
  induction bs generalizing xy with
  | nil => rfl
  | cons B bs ih =>
    exact thenLaw_support _ _ _ (arm_sound ws os d q hd B) ih xy bad

/-- An upper bound on the surplus determines the schedule. The solver does
not need to know either the actual surplus or the successful guess. -/
theorem bounded_success (hd : d≤ws.length) (hq : q<2^(ws++os).length) (Fmax : ℕ)
    (small : binaryExcess (residueWeights (q:=q) (ws++os))≤Fmax) :
    (2:ℝ)/3 ≤ success (run ws os d q hd (guessSchedule Fmax)) := by
  let a := residueWeights (q:=q) (ws++os)
  let f := ResidueKey ws os q
  have hcard : Fintype.card (∀ _ : Fin (ws++os).length,Fin 2)=2^(ws++os).length := by simp
  have pos : 0<binaryExcess a := IdealSampler.excess_pos_of_pigeonhole f (hcard ▸ hq)
  obtain ⟨B,hmem,hB,lo,hi⟩ := guessSchedule_has_correct_scale Fmax (binaryExcess a) pos small
  have good := attempt_success ws os d q hd hq B hB lo hi
  have goodArm : (2:ℝ)/3 ≤ success (arm ws os d q hd B) := by
    unfold arm
    rw [dite_eq_left hB]
    apply retry_two_thirds
    change (3:ℝ)/2048 ≤ ∑ xy, (attempt ws os d q hd B hB).weight (some xy) at good
    rw [attempt_sum_some] at good
    norm_num
    linarith
  have le := run_failure ws os d q hd _ B hmem
  unfold success at goodArm ⊢
  rw [attempt_sum_some] at goodArm ⊢
  linarith

end
end PESS.QRACMSampledRecovery
