import Historical.MarkerRead
import Historical.ModularCost

/-! Rebuild the finite native measured-source schedule around a supplied
target execution. The later modular specialization supplies the native
replacement marker, with its own cost, space and zero-read certificate. -/
namespace PESS.PaperNoReadSchedule

open CarryCore CompactBoxSplit DenseBin DenseAlgorithmLaw HybridExecution QuantumUniformSolver
open QuantumExcessExecution NumericSamplerResources

def Zero {A : Type} (e : Execution A) := ∀ z, (e.usage z).tableReads = 0

theorem zero_prepend {A : Type} (e : Execution A) (t : List DenseAlgorithmBinTrace.Event)
    (u : Usage) (hz : Zero e) (hu : u.tableReads = 0) : Zero (e.prepend t u) := by
  intro z; change u.tableReads + (e.usage z).tableReads = 0; rw [hu,Nat.zero_add]; exact hz z

theorem zero_retain {A : Type} (e : Execution A) (n : ℕ) (hz : Zero e) : Zero (e.retain n) := hz

theorem zero_bind {A B : Type} [Fintype A] (e : Execution A) (f : A → Execution B)
    (he : Zero e) (hf : ∀a, Zero (f a)) : Zero (e.bind f) := by
  intro z; change (e.usage z.1).tableReads + ((f (e.flow.result z.1)).usage z.2).tableReads = 0
  rw [he z.1,Nat.zero_add]; exact hf _ z.2

theorem zero_follow {A : Type} (e f : Execution (Option A)) (he : Zero e) (hf : Zero f) :
    Zero (e.followed f) := by
  intro z
  change (e.usage z.1).tableReads + (match e.flow.result z.1 with
    | some _ => Usage.empty | none => f.usage z.2).tableReads = 0
  rw [he z.1,Nat.zero_add]; cases e.flow.result z.1 with
  | none => exact hf z.2
  | some _ => rfl

theorem zero_repeat {A : Type} (e : Execution (Option A)) (he : Zero e) (n : ℕ) :
    Zero (e.repeated n) := by
  intro z
  change (Execution.retryUsage e z).tableReads = 0
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases z with ⟨x,t⟩
    change (e.usage x).tableReads + (match e.flow.result x with
      | some _ => Usage.empty | none => Execution.retryUsage e t).tableReads = 0
    rw [he x,Nat.zero_add]; cases e.flow.result x with
    | none => exact ih t
    | some _ => rfl

variable {m q : ℕ} [NeZero q]
variable (d : Fin m → ℕ) (a : Fin m → ZMod q) (hd : ∀j, 1 ≤ d j)
variable (i : Fin m) (h : ℕ) (hh : 0<h) [Nonempty (Right d i h)]
variable (tab : SortedDictionary.Prepared (LowDigits d i h))
variable (target : ZMod q → Execution (Option (DigitBox d × DigitBox d)))

noncomputable def attempt (B : ℕ) (hB : 0 < B) : Execution (Option (DigitBox d × DigitBox d)) :=
  (NativeSmallExecution.sample d a B hB).bind (fun o => match o with
    | none => Execution.atom (pureLaw none) [] Usage.empty
    | some y => target y)

noncomputable def schedule : (bs : List ℕ) → (∀B ∈ bs, 0 < B) → Execution (Option (DigitBox d × DigitBox d))
  | [], _ => Execution.atom failLaw [] Usage.empty
  | B :: bs, pos =>
      ((attempt d a target B (pos B (List.mem_cons_self ..))).repeated 1024).followed
        (schedule bs (fun C hC => pos C (List.mem_cons_of_mem B hC)))

theorem attempt_output (B : ℕ) (hB : 0 < B)
    (H : ∀y, (target y).output = QuantumCompactSampler.capturedTargetLaw
      (split d a i h hh) ModularBoxSchedule.code tab y) :
    (attempt d a target B hB).output = NativeCompactSchedule.attempt d a hd i h hh tab B := by
  rw [attempt,Execution.bind_output,NativeSmallExecution.sample_output,NativeCompactSchedule.attempt_refines]
  unfold NativeNumericSchedule.attempt
  congr 1
  funext o; cases o with
  | none => exact Execution.atom_output _ _ _
  | some y => exact H y

theorem schedule_output (bs : List ℕ) (pos : ∀B ∈ bs, 0<B)
    (H : ∀y, (target y).output = QuantumCompactSampler.capturedTargetLaw
      (split d a i h hh) ModularBoxSchedule.code tab y) :
    (schedule d a target bs pos).output = NativeCompactSchedule.schedule d a hd i h hh tab bs := by
  induction bs with
  | nil => exact Execution.atom_output _ _ _
  | cons B bs ih =>
    simp only [schedule, Execution.followed_output, Execution.repeated_output,
      attempt_output d a hd i h hh tab target _ _ H,ih,NativeCompactSchedule.schedule]

theorem schedule_zero (bs : List ℕ) (pos : ∀B ∈ bs, 0<B) (H : ∀y, Zero (target y)) :
    Zero (schedule d a target bs pos) := by
  induction bs with
  | nil => intro z; rfl
  | cons B bs ih =>
    apply zero_follow _ _ _ (ih _)
    apply zero_repeat
    apply zero_bind
    · intro z; rfl
    · intro o; cases o with
      | none => intro z; rfl
      | some y => exact H y

theorem schedule_space (bs : List ℕ) (pos : ∀B ∈ bs, 0<B) (bits records : ℕ)
    (Hs : ∀B ∈ bs, NativeSamplerSpace.activeBits d a (QuantumNumericSampler.precision B) B ≤ bits)
    (Ht : ∀y, (target y).SpaceBound bits records) :
    (schedule d a target bs pos).SpaceBound bits records := by
  induction bs with
  | nil => intro z; exact Usage.empty_space _ _
  | cons B bs ih =>
    apply Execution.followed_space
    · apply Execution.repeated_space
      apply Execution.bind_space
      · exact Execution.space_mono _ (NativeSmallExecution.sample_space d a _ _) (Hs B (by simp)) (Nat.zero_le _)
      · intro o; cases o with
        | none => intro z; exact Usage.empty_space _ _
        | some y => exact Ht y
    · exact ih _ (fun C hc => Hs C (by simp [hc]))

theorem attempt_work (B : ℕ) (hB : 0 < B) (T : ℕ) (Ht : ∀y, (target y).WorkBound (T : ℝ)) :
    (attempt d a target B hB).WorkBound ((NativeSamplerCost.attemptCap d a B+T:ℕ):ℝ) := by
  rw [Nat.cast_add]; apply Execution.bind_workBound
  · exact NativeSmallExecution.sample_workBound d a B hB
  · intro o
    cases o with
    | none => intro z; simp only [Execution.atom, Usage.empty, Usage.work,Nat.add_zero,Nat.cast_zero]; positivity
    | some y => exact Ht y

theorem schedule_work (bs : List ℕ) (pos : ∀B ∈ bs, 0<B) (K addCost : ℕ)
    (Hs : ∀ B ∈ bs, NativeSamplerCost.preparationEvents d a (QuantumNumericSampler.precision B) B ≤ K)
    (Hf : ∀ B ∈ bs, NativeSamplerCost.zeroEvents q + 1 +
      NativeSamplerCost.measurementEvents (q:=q) (QuantumNumericSampler.precision B) ≤ K)
    (Hq : CompactExecutionBounds.workScale (q:=q) d i h tab ≤ K)
    (Ht : ∀y, (target y).WorkBound ((3 * SearchExecution.searchCap (Right d i h) *
      (CompactExecutionBounds.workScale (q:=q) d i h tab + addCost) : ℕ):ℝ)) :
    (schedule d a target bs pos).WorkBound
      ((4*(bs.map (fun B => 1024*(naturalIterationCap B+2*SearchExecution.searchCap (Right d i h)))).sum*
        (K+addCost):ℕ):ℝ) := by
  induction bs with
  | nil => intro z; simp [schedule,Execution.atom,Usage.empty,Usage.work]
  | cons B bs ih =>
    let cap := SearchExecution.searchCap (Right d i h)
    let scale := CompactExecutionBounds.workScale (q:=q) d i h tab
    have old := NativeSmallBudget.attemptWork_bound d a i h tab B K (Hs B (by simp)) (Hf B (by simp)) Hq
    change NativeSamplerCost.attemptCap d a B+3*cap*scale ≤ 4*(naturalIterationCap B+2*cap)*K at old
    have lift : NativeSamplerCost.attemptCap d a B+3*cap*(scale+addCost) ≤
        4*(naturalIterationCap B+2*cap)*(K+addCost) := by nlinarith only [old]
    have one := Execution.workBound_mono _ (attempt_work d a target B (pos B (by simp)) _ Ht)
      (show ((NativeSamplerCost.attemptCap d a B+3*cap*(scale+addCost):ℕ):ℝ) ≤ ((4*(naturalIterationCap B+2*cap)*(K+addCost):ℕ):ℝ) by exact_mod_cast lift)
    have head := Execution.repeated_workBound _ 1024 _ (Nat.cast_nonneg _) one
    have tail := ih (fun C hc => pos C (by simp [hc]))
      (fun C hc => Hs C (by simp [hc])) (fun C hc => Hf C (by simp [hc]))
    have both := Execution.followed_workBound _ _ _ _ (Nat.cast_nonneg _) head tail
    convert both using 1
    · rfl
    · simp only [List.map_cons,List.sum_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,cap]
      ring

end PESS.PaperNoReadSchedule
