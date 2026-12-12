import Analysis.FiniteAbelianCollisionAttempt

/-! On every history, stop on a successful search. The work bound
counts all attempts and scales, and the space bound reuses registers. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open FiniteAbelianPolynomial FiniteAbelianResourceSize FiniteAbelianCircuitWidths
open FiniteAbelianRadixPrograms QuantumPaddedExecution QuantumSourceCircuit SearchExecution
open FiniteAbelianSubmission FiniteAbelianCircuitSampler
local notation "L₀" => length q d
local notation "M₀" => (∏ i,d i)
local notation "D₀" => Digits d
variable [∀ i, NeZero (d i)]
open HybridExecution DenseBin DenseAlgorithmLaw ProbabilisticControl AlgorithmComposition QuantumUniformSolver
open QuantumAmplification SearchReindex
local notation "V₀" => value d a
local notation "Q₀" => Fintype.card (Group q)
local notation "T₀" => Option (Digits d × Digits d)

def Limited {A : Type} (e : Execution A) (time : ℝ) (bits : ℕ) :=
  e.WorkBound time ∧ e.SpaceBound bits 0 ∧ ∀ h, (e.usage h).tableReads = 0

section Composition
variable {A : Type} [Fintype A] {e f : Execution (Option A)} {s t : ℝ} {bits : ℕ}

theorem Limited.chain (he : Limited e s bits) (hf : Limited f t bits) (ht : 0 ≤ t) :
    Limited (e.followed f) (s+t) bits := by
  refine ⟨Execution.followed_workBound _ _ _ _ ht he.1 hf.1,
    Execution.followed_space _ _ _ _ he.2.1 hf.2.1,?_⟩
  intro h
  simp only [Execution.followed,Usage.thenUse,he.2.2,zero_add]
  cases e.flow.result h.1
  · exact hf.2.2 _
  · rfl

theorem Limited.retry (he : Limited e s bits) (n : ℕ) (hs : 0 ≤ s) :
    Limited (e.repeated n) (n*s) bits := by
  refine ⟨Execution.repeated_workBound _ _ _ hs he.1,Execution.repeated_space _ _ _ _ he.2.1,?_⟩
  change ∀ h : DenseAlgorithmTape.Tape e.History n, (Execution.retryUsage e h).tableReads=0
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    rintro ⟨h,hs'⟩
    rw [Execution.retryUsage,Usage.thenUse]
    simp only [he.2.2,zero_add]
    cases e.flow.result h
    · exact ih hs'
    · rfl

end Composition

def loop : List ℕ → Execution T₀
  | [] => Execution.atom failLaw [] Usage.empty
  | B :: bs => ((one q d a B).repeated 320).followed (loop bs)

theorem loop_output (bs : List ℕ) :
    (loop q d a bs).output = schedule (bs.map (stage q d a)) := by
  induction bs with
  | nil => exact Execution.atom_output _ _ _
  | cons B bs ih =>
    rw [loop,Execution.followed_output,Execution.repeated_output,one_output,ih]
    rfl

local notation "rt₀" => Real.sqrt (2*((M₀:ℕ):ℝ))
def runTime (L : ℕ) := (L+2)*(320*oneTime L)

theorem loop_limit (hp : 0<M₀) (bs : List ℕ) (mem : ∀ B∈bs, B ∈ guessSchedule M₀) :
    Limited (loop q d a bs) (bs.length*(320*((oneTime L₀:ℝ)*rt₀))) (oneSpace L₀) := by
  induction bs with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact ⟨fun _ => by change ((0:ℕ):ℝ)≤0; simp,fun _ => ⟨Nat.zero_le _,le_rfl⟩,fun _ => rfl⟩
  | cons B bs ih =>
    have H : Limited (one q d a B) ((oneTime L₀:ℝ)*rt₀) (oneSpace L₀) :=
      one_bounds q d a B hp (mem B (by simp))
    have R := H.retry 320 (by positivity)
    have F := ih (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    rw [loop,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact R.chain F (by positivity)

theorem loop_all (hp : 0<M₀) :
    Limited (loop q d a (guessSchedule M₀)) ((runTime L₀:ℝ)*rt₀) (oneSpace L₀) := by
  have H := loop_limit q d a hp (guessSchedule M₀) (fun _ h => h)
  refine ⟨fun h => (H.1 h).trans ?_,H.2⟩
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (num_scales q d hp)) (by positivity)).trans_eq
  simp only [runTime,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

end
end PESS.FiniteAbelianCollision
