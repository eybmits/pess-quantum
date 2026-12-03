module

public import PESS.QuantumCompactSampler
public import PESS.QuantumUniformSolver

@[expose] public section

namespace PESS.ModularCompactSchedule

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.ProbabilisticControl PESS.QuantumUniformSolver
open PESS.CompactDictionary PESS.QuantumCompactSampler

variable {q : ℕ} [NeZero q] {X L R : Type*}
  [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

variable (D : Split X L R (ZMod q)) (code : ZMod q → ℤ)
    (hcode : Function.Injective code) (leftInputs : List L)
    (hcomplete : ∀ l, l ∈ leftInputs)

/-- The actual small-excess dyadic schedule, with independent resets and
immediate stopping after a validated collision. The compact table is fixed. -/
noncomputable def sampledSchedule : List ℕ → Law (Option (X × X))
  | [] => failLaw
  | B :: bs => thenLaw (retryLaw (sampledAttemptLaw D code leftInputs B) 512)
      (sampledSchedule bs)

theorem sampledSchedule_support (bs : List ℕ) (xy : X × X)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (sampledSchedule D code leftInputs bs).weight (some xy) = 0 := by
  induction bs generalizing xy with
  | nil => rfl
  | cons B bs ih =>
      exact thenLaw_support _ _ (fun xy : X × X => xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)
        (retry_preserves_support _ _ (sampledAttemptLaw_support D code leftInputs B) 512)
        ih xy hinvalid

theorem sampledSchedule_failure_le_member (bs : List ℕ) (B : ℕ) (hB : B ∈ bs) :
    (sampledSchedule D code leftInputs bs).weight none ≤
      (retryLaw (sampledAttemptLaw D code leftInputs B) 512).weight none := by
  induction bs with
  | nil => simp at hB
  | cons C bs ih =>
      rcases List.mem_cons.mp hB with he | ht
      · subst C; exact thenLaw_failure_le_first _ _
      · exact (thenLaw_failure_le_second _ _).trans (ih ht)

include hcode hcomplete in
theorem sampledSchedule_success (Delta : ℕ)
    (hclean : (prepared D code leftInputs).collision = none)
    (hqX : q < Fintype.card X)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (sampledSchedule D code leftInputs (guessSchedule Delta)) := by
  obtain ⟨B, hmem, hB, hFB, hBF⟩ := guessSchedule_has_correct_scale Delta
    (ExcessProfile.excess (ExcessFourier.multiplicity D.value))
    (IdealSampler.excess_pos_of_pigeonhole D.value hqX) hF
  have hsingle := sampledAttemptLaw_success D code hcode leftInputs hcomplete hclean B hqX hB hFB hBF
  have hrep : (2 : ℝ) / 3 ≤ success (retryLaw (sampledAttemptLaw D code leftInputs B) 512) := by
    apply retry_two_thirds
    rw [success, attempt_sum_some] at hsingle
    norm_num
    linarith
  have hfail := sampledSchedule_failure_le_member D code leftInputs (guessSchedule Delta) B hmem
  rw [success, attempt_sum_some] at hrep ⊢
  linarith

/-- Sort and inspect the table once, then execute the dyadic schedule. -/
noncomputable def smallLaw (embed : L → X) (Delta : ℕ) : Law (Option (X × X)) :=
  match (prepared D code leftInputs).collision with
  | none => sampledSchedule D code leftInputs (guessSchedule Delta)
  | some lr => pureLaw (some (embed lr.1, embed lr.2))

include hcode in
theorem smallLaw_support (zeroRight : R) (embed : L → X)
    (hembed : ∀ l, D.encode (embed l) = (l, zeroRight))
    (hn : leftInputs.Nodup) (Delta : ℕ) (xy : X × X)
    (hinvalid : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (smallLaw D code leftInputs embed Delta).weight (some xy) = 0 := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
      simp only [smallLaw, hc]
      exact sampledSchedule_support D code leftInputs _ xy hinvalid
  | some lr =>
      have hv := internal_collision_lifts D code hcode leftInputs zeroRight embed hembed hn lr.1 lr.2 hc
      simp only [smallLaw, hc, pureLaw, Option.some.injEq]
      split_ifs with he
      · have : xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2 := by simpa only [← he] using hv
        exact False.elim (hinvalid this)
      · rfl

include hcode hcomplete in
theorem smallLaw_success (embed : L → X) (Delta : ℕ)
    (hqX : q < Fintype.card X)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (smallLaw D code leftInputs embed Delta) := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
      simp only [smallLaw, hc]
      exact sampledSchedule_success D code hcode leftInputs hcomplete Delta hc hqX hF
  | some lr => norm_num [smallLaw, hc, pure_success]

/-- Each scheduled attempt has one sampler and at most two compact witness
searches. This counter expands the actual finite schedule and repetitions. -/
def iterationBudget (Delta : ℕ) : ℕ :=
  ((guessSchedule Delta).map (fun B =>
    512 * (QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R))).sum

omit [NeZero q] [Fintype X] [DecidableEq X] [DecidableEq R] in
theorem guessSchedule_member_bound (Delta B : ℕ) (hD : 0 < Delta)
    (hB : B ∈ guessSchedule Delta) : 0 < B ∧ B ≤ 2 * Delta := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
  have hk' : k ≤ Nat.log2 Delta + 1 := by have := List.mem_range.mp hk; omega
  have hp : 2 ^ k ≤ 2 ^ (Nat.log2 Delta + 1) := Nat.pow_le_pow_right (by decide) hk'
  have hlast : 2 ^ (Nat.log2 Delta + 1) ≤ 2 * Delta := by
    rw [pow_succ]
    nlinarith [Nat.log2_self_le hD.ne']
  exact ⟨by positivity, hp.trans hlast⟩

omit [NeZero q] [Fintype X] [DecidableEq X] [DecidableEq R] in
theorem iterationBudget_bound (Delta : ℕ) (hD : 0 < Delta) :
    (iterationBudget (R := R) Delta : ℝ) ≤
      32768 * (Nat.log2 Delta + 2 : ℕ) *
        (Real.sqrt Delta + Real.sqrt (Fintype.card R)) := by
  have hlen : (guessSchedule Delta).length = Nat.log2 Delta + 2 := by simp [guessSchedule]
  have hpoint : ∀ B ∈ guessSchedule Delta,
      (512 * (QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R) : ℕ) ≤
        32768 * (Real.sqrt Delta + Real.sqrt (Fintype.card R)) := by
    intro B hB
    obtain ⟨hpos, hmax⟩ := guessSchedule_member_bound Delta B hD hB
    have hc := QuantumCompactSampler.search_iteration_budget (R := R) B hpos
    have hs : Real.sqrt B ≤ 2 * Real.sqrt Delta := by
      have hBr : (B : ℝ) ≤ 2 * Delta := by exact_mod_cast hmax
      have hBs := Real.sq_sqrt (show (0 : ℝ) ≤ B by positivity)
      have hDs := Real.sq_sqrt (show (0 : ℝ) ≤ Delta by positivity)
      nlinarith [Real.sqrt_nonneg B, Real.sqrt_nonneg Delta]
    push_cast at hc ⊢
    nlinarith
  unfold iterationBudget
  rw [Nat.cast_list_sum, List.map_map]
  have he : (List.map (fun B =>
      ((512 * (QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R) : ℕ) : ℝ))
        (guessSchedule Delta)).sum ≤
      (guessSchedule Delta).length * (32768 * (Real.sqrt Delta + Real.sqrt (Fintype.card R))) := by
    exact List.sum_le_sum (by intro a ha; exact hpoint a ha) |>.trans_eq (by simp)
  change (List.map (fun B =>
    ((512 * (QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R) : ℕ) : ℝ))
    (guessSchedule Delta)).sum ≤ _
  calc
    _ ≤ (guessSchedule Delta).length * (32768 * (Real.sqrt Delta + Real.sqrt (Fintype.card R))) := he
    _ = _ := by rw [hlen]; ring

end PESS.ModularCompactSchedule
