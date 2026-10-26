module

public import PESS.DenseAlgorithmExecution

@[expose] public section

/-!
# Finite executed histories with separate native/read/classical resources

The finite choice and stopping semantics are exactly those of `Execution`.
Concrete quantum leaves supply their actual Born laws and their own emitted
circuit/read counters. The old macro trace is retained as a proof ledger;
native gates are never reclassified as classical operations. Time counters
add under sequencing, while live workspace and retained records use maxima.
-/

namespace PESS.HybridExecution

open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmBinTrace

structure Usage where
  classicalOps : ℕ := 0
  nativeEvents : ℕ := 0
  tableReads : ℕ := 0
  activeBits : ℕ := 0
  retainedRecords : ℕ := 0
  deriving DecidableEq

namespace Usage

def empty : Usage := {}

def thenUse (a b : Usage) : Usage where
  classicalOps := a.classicalOps + b.classicalOps
  nativeEvents := a.nativeEvents + b.nativeEvents
  tableReads := a.tableReads + b.tableReads
  activeBits := max a.activeBits b.activeBits
  retainedRecords := max a.retainedRecords b.retainedRecords

def work (u : Usage) : ℕ := u.classicalOps + u.nativeEvents + u.tableReads

/-- Add an explicitly retained enclosing table to every live snapshot. -/
def retain (u : Usage) (records : ℕ) : Usage :=
  { u with retainedRecords := records + u.retainedRecords }

theorem work_retain (u : Usage) (records : ℕ) : (u.retain records).work = u.work := rfl

theorem work_thenUse (a b : Usage) : (a.thenUse b).work = a.work + b.work := by
  simp only [thenUse, work]
  omega

theorem work_empty : empty.work = 0 := rfl

theorem thenUse_empty (a : Usage) : a.thenUse empty = a := by
  cases a
  simp [thenUse, empty]

theorem empty_thenUse (a : Usage) : empty.thenUse a = a := by
  cases a
  simp [thenUse, empty]

def SpaceBound (u : Usage) (bits records : ℕ) : Prop :=
  u.activeBits ≤ bits ∧ u.retainedRecords ≤ records

theorem thenUse_space (a b : Usage) (bits records : ℕ)
    (ha : a.SpaceBound bits records) (hb : b.SpaceBound bits records) :
    (a.thenUse b).SpaceBound bits records :=
  ⟨max_le ha.1 hb.1, max_le ha.2 hb.2⟩

theorem empty_space (bits records : ℕ) : empty.SpaceBound bits records :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩

end Usage

structure Execution (A : Type) where
  flow : DenseAlgorithmExecution.Execution A
  usage : flow.History → Usage

namespace Execution

variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]

abbrev History (e : Execution A) := e.flow.History

noncomputable def output [DecidableEq A] (e : Execution A) : Law A := e.flow.output

def WorkBound (e : Execution A) (b : ℝ) : Prop := ∀h, (e.usage h |>.work : ℝ) ≤ b

def NativeBound (e : Execution A) (b : ℝ) : Prop := ∀h, ((e.usage h).nativeEvents : ℝ) ≤ b

def ReadBound (e : Execution A) (b : ℝ) : Prop := ∀h, ((e.usage h).tableReads : ℝ) ≤ b

def SpaceBound (e : Execution A) (bits records : ℕ) : Prop :=
  ∀h, (e.usage h).SpaceBound bits records

/-- A same-history comparison with the original macro count. -/
def Overhead (e : Execution A) (factor : ℝ) : Prop :=
  ∀h, ((e.usage h).work : ℝ) ≤ factor * (traceCount (e.flow.trace h) : ℝ)

theorem workBound_native (e : Execution A) (b : ℝ) (he : e.WorkBound b) : e.NativeBound b := by
  intro h
  have hu : (e.usage h).nativeEvents ≤ (e.usage h).work := by unfold Usage.work; omega
  have hc : ((e.usage h).nativeEvents : ℝ) ≤ ((e.usage h).work : ℝ) := by exact_mod_cast hu
  exact hc.trans (he h)

theorem workBound_reads (e : Execution A) (b : ℝ) (he : e.WorkBound b) : e.ReadBound b := by
  intro h
  have hu : (e.usage h).tableReads ≤ (e.usage h).work := by unfold Usage.work; omega
  have hc : ((e.usage h).tableReads : ℝ) ≤ ((e.usage h).work : ℝ) := by exact_mod_cast hu
  exact hc.trans (he h)

theorem overhead_workBound (e : Execution A) (factor b : ℝ) (hf : 0 ≤ factor)
    (he : e.Overhead factor) (hb : e.flow.Bounded b) : e.WorkBound (factor * b) := by
  intro h
  exact (he h).trans (mul_le_mul_of_nonneg_left (hb h) hf)

noncomputable def atom (p : Law A) (trace : List Event) (usage : Usage) : Execution A where
  flow := DenseAlgorithmExecution.Execution.atom p trace
  usage := fun _ => usage

theorem atom_output [DecidableEq A] (p : Law A) (trace : List Event) (usage : Usage) :
    (atom p trace usage).output = p := DenseAlgorithmExecution.Execution.atom_output p trace

theorem atom_usage (p : Law A) (trace : List Event) (usage : Usage) (h : A) :
    (atom p trace usage).usage h = usage := rfl

theorem atom_overhead (p : Law A) (trace : List Event) (u : Usage) (factor : ℝ)
    (hu : (u.work : ℝ) ≤ factor * (traceCount trace : ℝ)) :
    (atom p trace u).Overhead factor := fun _ => hu

def mapped (e : Execution A) (f : A → B) : Execution B where
  flow := e.flow.mapped f
  usage := e.usage

/-- An enclosing table remains allocated throughout this selected execution. -/
def retain (e : Execution A) (records : ℕ) : Execution A where
  flow := e.flow
  usage h := (e.usage h).retain records

theorem retain_flow (e : Execution A) (records : ℕ) : (e.retain records).flow = e.flow := rfl

theorem retain_output [DecidableEq A] (e : Execution A) (records : ℕ) :
    (e.retain records).output = e.output := rfl

theorem retain_overhead (e : Execution A) (records : ℕ) (factor : ℝ) (he : e.Overhead factor) :
    (e.retain records).Overhead factor := he

theorem retain_space (e : Execution A) (records bits previous : ℕ) (he : e.SpaceBound bits previous) :
    (e.retain records).SpaceBound bits (records + previous) := by
  intro h
  exact ⟨(he h).1, Nat.add_le_add_left (he h).2 records⟩

theorem mapped_output [DecidableEq A] [DecidableEq B] (e : Execution A) (f : A → B) :
    (e.mapped f).output = mapLaw e.output f := DenseAlgorithmExecution.Execution.mapped_output e.flow f

theorem mapped_usage (e : Execution A) (f : A → B) (h : e.History) :
    (e.mapped f).usage h = e.usage h := rfl

theorem mapped_overhead (e : Execution A) (f : A → B) (factor : ℝ) (he : e.Overhead factor) :
    (e.mapped f).Overhead factor := he

def prepend (e : Execution A) (events : List Event) (u : Usage) : Execution A where
  flow := e.flow.prepend events
  usage h := u.thenUse (e.usage h)

theorem prepend_output [DecidableEq A] (e : Execution A) (events : List Event) (u : Usage) :
    (e.prepend events u).output = e.output := rfl

theorem prepend_usage (e : Execution A) (events : List Event) (u : Usage) (h : e.History) :
    (e.prepend events u).usage h = u.thenUse (e.usage h) := rfl

theorem prepend_overhead (e : Execution A) (events : List Event) (u : Usage) (factor : ℝ)
    (hu : (u.work : ℝ) ≤ factor * (traceCount events : ℝ)) (he : e.Overhead factor) :
    (e.prepend events u).Overhead factor := by
  intro h
  change ((u.thenUse (e.usage h)).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Nat.cast_add]
  change _ ≤ factor * (traceCount (events ++ e.flow.trace h) : ℝ)
  rw [DenseAlgorithmExecution.Execution.traceCount_append, Nat.cast_add, mul_add]
  exact add_le_add hu (he h)

noncomputable def mixed (p : Law Z) (e : Z → Execution A) : Execution A where
  flow := DenseAlgorithmExecution.Execution.mixed p (fun z => (e z).flow)
  usage h := (e h.1).usage h.2

theorem mixed_output [DecidableEq A] (p : Law Z) (e : Z → Execution A) :
    (mixed p e).output = bindLaw p (fun z => (e z).output) :=
  DenseAlgorithmExecution.Execution.mixed_output p (fun z => (e z).flow)

theorem mixed_usage (p : Law Z) (e : Z → Execution A) (h : (z : Z) × (e z).History) :
    (mixed p e).usage h = (e h.1).usage h.2 := rfl

theorem mixed_overhead (p : Law Z) (e : Z → Execution A) (factor : ℝ)
    (he : ∀z, (e z).Overhead factor) : (mixed p e).Overhead factor :=
  fun h => he h.1 h.2

theorem mixed_workBound (p : Law Z) (e : Z → Execution A) (b : ℝ)
    (he : ∀z, (e z).WorkBound b) : (mixed p e).WorkBound b := fun h => he h.1 h.2

theorem mixed_space (p : Law Z) (e : Z → Execution A) (bits records : ℕ)
    (he : ∀z, (e z).SpaceBound bits records) : (mixed p e).SpaceBound bits records :=
  fun h => he h.1 h.2

def retryUsage (e : Execution (Option A)) : {n : ℕ} → Tape e.History n → Usage
  | 0, _ => Usage.empty
  | _ + 1, (h, rest) => (e.usage h).thenUse (match e.flow.result h with
      | some _ => Usage.empty
      | none => retryUsage e rest)

noncomputable def repeated (e : Execution (Option A)) (n : ℕ) : Execution (Option A) where
  flow := e.flow.repeated n
  usage := retryUsage e

theorem repeated_output [DecidableEq A] (e : Execution (Option A)) (n : ℕ) :
    (e.repeated n).output = ProbabilisticControl.retryLaw e.output n :=
  DenseAlgorithmExecution.Execution.repeated_output e.flow n

theorem repeated_usage (e : Execution (Option A)) (n : ℕ) (h : Tape e.History n) :
    (e.repeated n).usage h = retryUsage e h := rfl

theorem repeated_overhead (e : Execution (Option A)) (n : ℕ) (factor : ℝ)
    (he : e.Overhead factor) : (e.repeated n).Overhead factor := by
  intro tape
  change ((retryUsage e tape).work : ℝ) ≤ factor * (traceCount (DenseAlgorithmExecution.Execution.retryTrace e.flow tape) : ℝ)
  induction n with
  | zero => simp [retryUsage, Usage.work_empty, DenseAlgorithmExecution.Execution.retryTrace, traceCount]
  | succ n ih =>
    rcases tape with ⟨h, rest⟩
    rw [retryUsage, Usage.work_thenUse, Nat.cast_add, DenseAlgorithmExecution.Execution.retryTrace,
      DenseAlgorithmExecution.Execution.traceCount_append, Nat.cast_add, mul_add]
    apply add_le_add (he h)
    cases hr : e.flow.result h with
    | some a => simp [Usage.work_empty, traceCount]
    | none => exact ih rest

theorem repeated_workBound (e : Execution (Option A)) (n : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (he : e.WorkBound b) : (e.repeated n).WorkBound (n * b) := by
  intro tape
  change ((retryUsage e tape).work : ℝ) ≤ _
  induction n with
  | zero => simp [retryUsage, Usage.work_empty]
  | succ n ih =>
    rcases tape with ⟨h, rest⟩
    rw [retryUsage, Usage.work_thenUse, Nat.cast_add]
    cases hr : e.flow.result h with
    | some a =>
      have hh := he h
      have hn : 0 ≤ (n : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb
      simp only [Usage.work_empty, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      nlinarith
    | none =>
      have hh := he h
      have ht := ih rest
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith

theorem repeated_space (e : Execution (Option A)) (n bits records : ℕ)
    (he : e.SpaceBound bits records) : (e.repeated n).SpaceBound bits records := by
  intro tape
  change (retryUsage e tape).SpaceBound bits records
  induction n with
  | zero => exact Usage.empty_space bits records
  | succ n ih =>
    rcases tape with ⟨h, rest⟩
    rw [retryUsage]
    apply Usage.thenUse_space _ _ _ _ (he h)
    cases hr : e.flow.result h with
    | some a => exact Usage.empty_space bits records
    | none => exact ih rest

noncomputable def followed (e f : Execution (Option A)) : Execution (Option A) where
  flow := e.flow.followed f.flow
  usage h := (e.usage h.1).thenUse (match e.flow.result h.1 with
    | some _ => Usage.empty
    | none => f.usage h.2)

theorem followed_output [DecidableEq A] (e f : Execution (Option A)) :
    (e.followed f).output = QuantumUniformSolver.thenLaw e.output f.output :=
  DenseAlgorithmExecution.Execution.followed_output e.flow f.flow

theorem followed_overhead (e f : Execution (Option A)) (factor : ℝ)
    (he : e.Overhead factor) (hf : f.Overhead factor) : (e.followed f).Overhead factor := by
  intro h
  change (((e.usage h.1).thenUse _).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Nat.cast_add]
  change _ ≤ factor * (traceCount (e.flow.trace h.1 ++ _) : ℝ)
  rw [DenseAlgorithmExecution.Execution.traceCount_append, Nat.cast_add, mul_add]
  apply add_le_add (he h.1)
  cases hr : e.flow.result h.1 with
  | some a => simp [Usage.work_empty, traceCount]
  | none => exact hf h.2

theorem followed_workBound (e f : Execution (Option A)) (a b : ℝ)
    (hb : 0 ≤ b) (he : e.WorkBound a) (hf : f.WorkBound b) :
    (e.followed f).WorkBound (a + b) := by
  intro h
  change (((e.usage h.1).thenUse _).work : ℝ) ≤ _
  rw [Usage.work_thenUse, Nat.cast_add]
  cases hr : e.flow.result h.1 with
  | some x =>
    simp only [Usage.work_empty, Nat.cast_zero, add_zero]
    exact (he h.1).trans (le_add_of_nonneg_right hb)
  | none => exact add_le_add (he h.1) (hf h.2)

theorem followed_space (e f : Execution (Option A)) (bits records : ℕ)
    (he : e.SpaceBound bits records) (hf : f.SpaceBound bits records) :
    (e.followed f).SpaceBound bits records := by
  intro h
  apply Usage.thenUse_space _ _ _ _ (he h.1)
  cases hr : e.flow.result h.1 with
  | some x => exact Usage.empty_space bits records
  | none => exact hf h.2

end Execution
end PESS.HybridExecution
