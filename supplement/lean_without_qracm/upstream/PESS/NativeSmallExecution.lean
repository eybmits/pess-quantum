module

public import PESS.CompactMeasuredExecution
public import PESS.NativeSamplerTrace
public import PESS.NativeSamplerCost
public import PESS.NativeSamplerSpace
public import PESS.NativeCompactSchedule
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Measured native source followed by the actual compact witness searches

The source ticket, measured residue, both witness-search tickets, and
measured right witnesses belong to one adaptive finite history. Its resource
record counts native circuit events, table reads and classical validation
separately. Later guesses and repetitions execute only after failure.
-/

namespace PESS.NativeSmallExecution

open scoped BigOperators
open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw
open QuantumExcessExecution NumericSamplerResources HybridExecution

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q)

def ticketBits (B : ℕ) : ℕ := Nat.log2 (16 * (Nat.sqrt B + 1))

noncomputable def sampleUsage (B j : ℕ) : Usage :=
  { classicalOps := 2 * timeBits q + QuantumSourceCircuit.indexBits q + QuantumNumericSampler.precision B + 18
    nativeEvents := NativeSamplerCost.amplificationEvents d a (QuantumNumericSampler.precision B) B j +
      phaseGateCount q (timeBits q) (timeBits_valid q) + ticketBits B
    activeBits := NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B }

theorem sampleUsage_work (B j : ℕ) :
    (sampleUsage d a B j).work = NativeSamplerCost.attemptEvents d a B j := by
  simp only [sampleUsage, Usage.work, NativeSamplerCost.attemptEvents,
    NativeSamplerCost.measurementEvents, QuantumNumericSampler.precision, ticketBits]
  omega

noncomputable def sample (B : ℕ) (hB : 0 < B) : Execution (Option (ZMod q)) :=
  Execution.mixed (NativeSamplerTrace.ticketLaw B) (fun ticket =>
    Execution.atom (NativeSamplerTrace.residueLawAt d a B ticket.val hB) []
      (sampleUsage d a B ticket.val))

theorem sample_output (B : ℕ) (hB : 0 < B) :
    (sample d a B hB).output = NativeNumericSource.residueLaw d a B := by
  rw [sample, Execution.mixed_output]
  simp only [Execution.atom_output]
  exact NativeSamplerTrace.residueLawAt_average d a B hB

theorem sample_workBound (B : ℕ) (hB : 0 < B) :
    (sample d a B hB).WorkBound (NativeSamplerCost.attemptCap d a B : ℝ) := by
  apply Execution.mixed_workBound
  intro ticket outcome
  change ((sampleUsage d a B ticket.val).work : ℝ) ≤ _
  rw [sampleUsage_work]
  exact_mod_cast NativeSamplerCost.attemptEvents_le d a B ticket.val ticket.isLt

theorem sample_space (B : ℕ) (hB : 0 < B) :
    (sample d a B hB).SpaceBound
      (NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B) 0 := by
  apply Execution.mixed_space
  intro ticket outcome
  exact ⟨le_rfl, le_rfl⟩

variable (hd : ∀j, 1 ≤ d j) (i : Fin m) (h : ℕ) (hh : 0 < h) [Nonempty (Right d i h)]
variable (table : SortedDictionary.Prepared (LowDigits d i h))

noncomputable def attempt (B : ℕ) (hB : 0 < B) : Execution (Option (DigitBox d × DigitBox d)) :=
  (sample d a B hB).bind (fun o => match o with
    | none => Execution.atom (pureLaw none) [] Usage.empty
    | some target => CompactMeasuredExecution.targetRun d a hd i h hh table target)

theorem attempt_output (B : ℕ) (hB : 0 < B) :
    (attempt d a hd i h hh table B hB).output = NativeCompactSchedule.attempt d a hd i h hh table B := by
  rw [attempt, Execution.bind_output, sample_output, NativeCompactSchedule.attempt_refines]
  unfold NativeNumericSchedule.attempt
  congr 1
  funext o
  cases o with
  | none => exact Execution.atom_output _ _ _
  | some target => exact CompactMeasuredExecution.targetRun_output d a hd i h hh table target

noncomputable def attemptWork (B : ℕ) : ℕ := NativeSamplerCost.attemptCap d a B +
  3 * SearchExecution.searchCap (Right d i h) * CompactExecutionBounds.workScale (q := q) d i h table

theorem attempt_workBound (B : ℕ) (hB : 0 < B) :
    (attempt d a hd i h hh table B hB).WorkBound (attemptWork d a i h table B : ℝ) := by
  have hf : ∀o : Option (ZMod q),
      (match o with
        | none => Execution.atom (pureLaw (none : Option (DigitBox d × DigitBox d))) [] Usage.empty
        | some target => CompactMeasuredExecution.targetRun d a hd i h hh table target).WorkBound
        ((3 * SearchExecution.searchCap (Right d i h) *
          CompactExecutionBounds.workScale (q := q) d i h table : ℕ) : ℝ) := by
    intro o
    cases o with
    | none =>
        intro history
        simp only [Execution.atom, Usage.empty, Usage.work, Nat.add_zero, Nat.cast_zero]
        positivity
    | some target => exact CompactMeasuredExecution.targetRun_workBound d a hd i h hh table target
  simpa only [attempt, attemptWork, Nat.cast_add] using
    Execution.bind_workBound (sample d a B hB) _ _ _ (sample_workBound d a B hB) hf

theorem attempt_space (B : ℕ) (hB : 0 < B) (bits records : ℕ)
    (hsource : NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B ≤ bits)
    (hquery : CompactExecutionBounds.activeCap (q := q) d i h table ≤ bits)
    (hrecords : CompactMeasuredExecution.recordsCap d i h table ≤ records) :
    (attempt d a hd i h hh table B hB).SpaceBound bits records := by
  apply Execution.bind_space
  · exact Execution.space_mono _ (sample_space d a B hB) hsource (Nat.zero_le _)
  · intro o
    cases o with
    | none => intro outcome; exact Usage.empty_space _ _
    | some target =>
        exact Execution.space_mono _
          (CompactMeasuredExecution.targetRun_space d a hd i h hh table target) hquery hrecords

noncomputable def schedule : (bs : List ℕ) → (∀B ∈ bs, 0 < B) → Execution (Option (DigitBox d × DigitBox d))
  | [], _ => Execution.atom QuantumUniformSolver.failLaw [] Usage.empty
  | B :: bs, positive =>
      ((attempt d a hd i h hh table B (positive B (List.mem_cons_self ..))).repeated 1024).followed
        (schedule bs (fun C hC => positive C (List.mem_cons_of_mem B hC)))

theorem schedule_output (bs : List ℕ) (positive : ∀B ∈ bs, 0 < B) :
    (schedule d a hd i h hh table bs positive).output =
      NativeCompactSchedule.schedule d a hd i h hh table bs := by
  induction bs with
  | nil => exact Execution.atom_output _ _ _
  | cons B bs ih =>
      simp only [schedule, Execution.followed_output, Execution.repeated_output,
        attempt_output, ih, NativeCompactSchedule.schedule]

noncomputable def scheduleWork (bs : List ℕ) : ℕ :=
  (bs.map (fun B => 1024 * attemptWork d a i h table B)).sum

theorem schedule_workBound (bs : List ℕ) (positive : ∀B ∈ bs, 0 < B) :
    (schedule d a hd i h hh table bs positive).WorkBound (scheduleWork d a i h table bs : ℝ) := by
  induction bs with
  | nil => intro history; exact le_rfl
  | cons B bs ih =>
      have head := Execution.repeated_workBound (attempt d a hd i h hh table B
        (positive B (List.mem_cons_self ..))) 1024 (attemptWork d a i h table B : ℝ)
        (Nat.cast_nonneg _) (attempt_workBound d a hd i h hh table B _)
      have tail := ih (fun C hC => positive C (List.mem_cons_of_mem B hC))
      have both := Execution.followed_workBound _ _ _ _ (Nat.cast_nonneg _) head tail
      simpa only [schedule, scheduleWork, List.map_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using both

theorem schedule_space (bs : List ℕ) (positive : ∀B ∈ bs, 0 < B) (bits records : ℕ)
    (hsource : ∀B ∈ bs, NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B ≤ bits)
    (hquery : CompactExecutionBounds.activeCap (q := q) d i h table ≤ bits)
    (hrecords : CompactMeasuredExecution.recordsCap d i h table ≤ records) :
    (schedule d a hd i h hh table bs positive).SpaceBound bits records := by
  induction bs with
  | nil => intro outcome; exact Usage.empty_space _ _
  | cons B bs ih =>
      apply Execution.followed_space
      · apply Execution.repeated_space
        exact attempt_space d a hd i h hh table B _ bits records
          (hsource B (List.mem_cons_self ..)) hquery hrecords
      · exact ih (fun C hC => positive C (List.mem_cons_of_mem B hC))
          (fun C hC => hsource C (List.mem_cons_of_mem B hC))

end PESS.NativeSmallExecution
