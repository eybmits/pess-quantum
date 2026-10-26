module

public import PESS.QuantumNumericCompact
public import PESS.ModularCompactSchedule

@[expose] public section

/-!
# A complete finite-precision small-excess schedule

A single table is prepared before all guesses and repetitions. Numerical
preparation and native measurement have a fixed explicit precision at every
guess. Every branch validates its output, and the schedule never receives the
unknown excess as an input.
-/

namespace PESS.QuantumNumericSchedule

open scoped BigOperators
open DenseBin DenseAlgorithmLaw ProbabilisticControl QuantumUniformSolver CompactDictionary

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q)
variable {X L R : Type*} [Fintype X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]
variable (D : Split X L R (ZMod q)) (code : ZMod q → ℤ)

/-- The fixed table is captured once and borrowed by every attempt. -/
noncomputable def sampledSchedule (table : SortedDictionary.Prepared L) :
    List ℕ → Law (Option (X × X))
  | [] => failLaw
  | B :: bs => thenLaw
      (retryLaw (QuantumNumericCompact.sampledAttemptLaw d a D code table B) 1024)
      (sampledSchedule table bs)

theorem sampledSchedule_support (table : SortedDictionary.Prepared L)
    (bs : List ℕ) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (sampledSchedule d a D code table bs).weight (some xy) = 0 := by
  induction bs generalizing xy with
  | nil => rfl
  | cons B bs ih =>
    exact thenLaw_support _ _ (fun xy : X × X => xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)
      (retry_preserves_support _ _
        (QuantumNumericCompact.sampledAttemptLaw_support d a D code table B) 1024)
      ih xy hbad

theorem sampledSchedule_failure_le_member (table : SortedDictionary.Prepared L)
    (bs : List ℕ) (B : ℕ) (hB : B ∈ bs) :
    (sampledSchedule d a D code table bs).weight none ≤
      (retryLaw (QuantumNumericCompact.sampledAttemptLaw d a D code table B) 1024).weight none := by
  induction bs with
  | nil => simp at hB
  | cons C bs ih =>
    rcases List.mem_cons.mp hB with he | ht
    · subst C; exact thenLaw_failure_le_first _ _
    · exact (thenLaw_failure_le_second _ _).trans (ih ht)

theorem sampledSchedule_success (hcode : Function.Injective code)
    (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)
    (e : X ≃ (∀ i : Fin m, Fin (d i)))
    (he : ∀ x, D.value x = ExcessFourier.boxSum d a (e x))
    (Delta : ℕ) (hclean : (prepared D code leftInputs).collision = none)
    (hqX : q < Fintype.card X)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success
      (sampledSchedule d a D code (prepared D code leftInputs) (guessSchedule Delta)) := by
  obtain ⟨B, hmem, hB, hFB, hBF⟩ := guessSchedule_has_correct_scale Delta
    (ExcessProfile.excess (ExcessFourier.multiplicity D.value))
    (IdealSampler.excess_pos_of_pigeonhole D.value hqX) hF
  have hsingle := QuantumNumericCompact.sampledAttemptLaw_success d a D code hcode
    leftInputs hcomplete e he hclean B hqX hB hFB hBF
  have hrep : (2 : ℝ) / 3 ≤ success (retryLaw
      (QuantumNumericCompact.sampledAttemptLaw d a D code (prepared D code leftInputs) B) 1024) := by
    apply retry_two_thirds
    rw [success, attempt_sum_some] at hsingle
    norm_num
    linarith
  have hfail := sampledSchedule_failure_le_member d a D code (prepared D code leftInputs)
    (guessSchedule Delta) B hmem
  rw [success, attempt_sum_some] at hrep ⊢
  linarith

/-- One concrete preprocessing step precedes all quantum iterations. -/
noncomputable def smallLaw (leftInputs : List L) (embed : L → X) (Delta : ℕ) :
    Law (Option (X × X)) :=
  let table := prepared D code leftInputs
  match table.collision with
  | none => sampledSchedule d a D code table (guessSchedule Delta)
  | some lr => pureLaw (some (embed lr.1, embed lr.2))

theorem smallLaw_support (hcode : Function.Injective code)
    (leftInputs : List L) (zeroRight : R) (embed : L → X)
    (hembed : ∀ l, D.encode (embed l) = (l, zeroRight))
    (hn : leftInputs.Nodup) (Delta : ℕ) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2)) :
    (smallLaw d a D code leftInputs embed Delta).weight (some xy) = 0 := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [smallLaw, hc]
    exact sampledSchedule_support d a D code _ _ xy hbad
  | some lr =>
    have hv := internal_collision_lifts D code hcode leftInputs zeroRight embed hembed hn lr.1 lr.2 hc
    simp only [smallLaw, hc, pureLaw, Option.some.injEq]
    split_ifs with he
    · have : xy.1 ≠ xy.2 ∧ D.value xy.1 = D.value xy.2 := by simpa only [← he] using hv
      exact False.elim (hbad this)
    · rfl

theorem smallLaw_success (hcode : Function.Injective code)
    (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)
    (e : X ≃ (∀ i : Fin m, Fin (d i)))
    (he : ∀ x, D.value x = ExcessFourier.boxSum d a (e x))
    (embed : L → X) (Delta : ℕ) (hqX : q < Fintype.card X)
    (hF : ExcessProfile.excess (ExcessFourier.multiplicity D.value) ≤ Delta) :
    (2 : ℝ) / 3 ≤ success (smallLaw d a D code leftInputs embed Delta) := by
  cases hc : (prepared D code leftInputs).collision with
  | none =>
    simp only [smallLaw, hc]
    exact sampledSchedule_success d a D code hcode leftInputs hcomplete e he Delta hc hqX hF
  | some lr => norm_num [smallLaw, hc, pure_success]

/-- Counts every capped sampler and both compact searches in the actual schedule. -/
def iterationBudget (Delta : ℕ) : ℕ :=
  ((guessSchedule Delta).map (fun B =>
    1024 * (QuantumExcessExecution.naturalIterationCap B + 2 * SearchExecution.searchCap R))).sum

omit [NeZero q] [Fintype X] [DecidableEq X] [DecidableEq R] in
theorem iterationBudget_twice (Delta : ℕ) :
    iterationBudget (R := R) Delta =
      2 * ModularCompactSchedule.iterationBudget (R := R) Delta := by
  unfold iterationBudget ModularCompactSchedule.iterationBudget
  generalize guessSchedule Delta = bs
  induction bs with
  | nil => simp
  | cons B bs ih => simp only [List.map_cons, List.sum_cons]; omega

omit [NeZero q] [Fintype X] [DecidableEq X] [DecidableEq R] in
theorem iterationBudget_bound (Delta : ℕ) (hD : 0 < Delta) :
    (iterationBudget (R := R) Delta : ℝ) ≤
      65536 * (Nat.log2 Delta + 2 : ℕ) *
        (Real.sqrt Delta + Real.sqrt (Fintype.card R)) := by
  rw [iterationBudget_twice, Nat.cast_mul, Nat.cast_ofNat]
  have h := ModularCompactSchedule.iterationBudget_bound (R := R) Delta hD
  linarith

end PESS.QuantumNumericSchedule
