import Historical.IntegerFairMain

/-! Composition of the ordinary peak field through the original stopped
integer and signed modular workflows. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

set_option maxHeartbeats 55000
open Classical

open HybridExecution IntegerFairComposition IntegerStructure PaperModular DenseBin DenseAlgorithmBinTrace

def WordsBound {A : Type} (E : Execution A) (limit : ℕ) :=
  ∀ h : E.History, (E.usage h).retainedRecords ≤ limit

namespace WordsBound

theorem prepend {A : Type} (E : Execution A) {trace : List Event} {u : Usage} {limit : ℕ}
    (initial : u.retainedRecords ≤ limit) (later : WordsBound E limit) :
    WordsBound (E.prepend trace u) limit := by
  intro h
  exact max_le initial (later h)

theorem mapped {A B : Type} (E : Execution A) (f : A → B) {limit : ℕ}
    (each : WordsBound E limit) : WordsBound (E.mapped f) limit := each

theorem followed {A : Type} (E F : Execution (Option A)) {limit : ℕ}
    (first : WordsBound E limit) (later : WordsBound F limit) :
    WordsBound (E.followed F) limit := by
  intro h
  obtain ⟨i,j⟩ := h
  have one := first i
  have two := later j
  change max (E.usage i).retainedRecords
      ((match E.flow.result i with | some _ => Usage.empty | none => F.usage j).retainedRecords) ≤ limit
  cases E.flow.result i <;> simp only [one,two,max_le_iff,Usage.empty,Nat.zero_le,and_self]

end WordsBound

open DenseAlgorithmLaw

private theorem phaseRelax {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)}
    {K b H M : ℕ} (P : Phase p K b) (h : K ≤ H) (mem : WordsBound P.exec M) :
    WordsBound (P.relax h).exec M := mem

private theorem phaseCharge {A : Type} [Fintype A] [DecidableEq A] {p : Law (Option A)}
    {K b M : ℕ} (P : Phase p K b) (W : ℕ) (mem : WordsBound P.exec M) :
    WordsBound (P.charge W).exec M := WordsBound.prepend _ (Nat.zero_le _) mem

private theorem phasePost {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {p : Law (Option A)} {K b M : ℕ} (P : Phase p K b) (f : Option A → Option B)
    (mem : WordsBound P.exec M) : WordsBound (P.post f).exec M := mem

private theorem phaseFollow {A : Type} [Fintype A] [DecidableEq A] {p q : Law (Option A)}
    {K H b M : ℕ} (P : Phase p K b) (Q : Phase q H b)
    (first : WordsBound P.exec M) (later : WordsBound Q.exec M) :
    WordsBound (P.follow Q).exec M := WordsBound.followed _ _ first later

private theorem phaseSequence {A T : Type} [Fintype A] [DecidableEq A] (xs : List T)
    (law : T → Law (Option A)) (K b M : ℕ) (each : ∀ x∈xs, Phase (law x) K b)
    (mem : ∀ x (hx : x∈xs), WordsBound (each x hx).exec M) :
    WordsBound (Phase.sequence xs law K b each).exec M := by
  induction xs with
  | nil => exact fun _ => Nat.zero_le _
  | cons x xs ih =>
    unfold Phase.sequence
    apply phaseFollow
    · exact mem x (by simp)
    · apply ih
      intro y hy
      exact mem y (List.mem_cons_of_mem _ hy)

open IntegerFairOriginal IntegerVisibleFamily

theorem large_words {n D b M : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (dense : Dense n D b) (mem : ∀ ws len bits, WordsBound (dense ws len bits).exec M) :
    WordsBound (large a hp dense).exec M := by
  unfold large
  apply phaseSequence
  intro c hc
  apply phasePost
  exact mem _ _ _

theorem small_words {n D L b M : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hn : 32≤n) (hs : IntegerSmallRun.Small a)
    (low : Low n L b) (dense : Dense n D b)
    (lowMem : ∀ q [NeZero q] l r fits len split small red, WordsBound (low q l r fits len split small red).exec M)
    (denseMem : ∀ ws len bits, WordsBound (dense ws len bits).exec M) :
    WordsBound (IntegerFairComposition.small a hp hn hs low dense).exec M := by
  unfold IntegerFairComposition.small
  apply phasePost
  apply phaseFollow
  · let p := IntegerSmallPlan.make a hp (IntegerSmallRun.window_ok a hn hs)
    exact @lowMem p.key.q ⟨p.key.positive.ne'⟩ _ _ _ _ _ _ _
  · apply phasePost
    exact denseMem _ _ _

/-- The original index and branch choice, with the ordinary peak property
proved inside each branch before transporting its output law. -/
noncomputable def coreWithWords {n D L b M : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (low : Low n L b) (dense : Dense n D b)
    (lowMem : ∀ q [NeZero q] l r fits len split small red, WordsBound (low q l r fits len split small red).exec M)
    (denseMem : ∀ ws len bits, WordsBound (dense ws len bits).exec M) :
    {P : Phase (IntegerFairOriginal.run a hp) (L+(n+1)*D) b // WordsBound P.exec M} := by
  by_cases hn : 32≤n
  · by_cases test : (IntegerInputWork.decideSmall a).1=true
    · have hs := (IntegerInputWork.decideSmall_value a).1 test
      rw [IntegerFairOriginal.run,dite_eq_left hn,dite_eq_left hs]
      let P := IntegerFairComposition.small a hp hn hs low dense
      exact ⟨P.relax (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) _),
        small_words a hp hn hs low dense lowMem denseMem⟩
    · have hs := fun h => test ((IntegerInputWork.decideSmall_value a).2 h)
      rw [IntegerFairOriginal.run,dite_eq_left hn,dite_eq_right hs]
      exact ⟨(large a hp dense).relax (Nat.le_add_left ..),large_words a hp dense denseMem⟩
  · rw [IntegerFairOriginal.run,dite_eq_right hn,←IntegerFiniteWork.run_value]
    exact ⟨(Phase.fixed _ b).relax (Nat.zero_le _),fun _ => Nat.zero_le _⟩

noncomputable def originalWithWords {n D L b M : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (low : Low n L b) (dense : Dense n D b)
    (lowMem : ∀ q [NeZero q] l r fits len split small red, WordsBound (low q l r fits len split small red).exec M)
    (denseMem : ∀ ws len bits, WordsBound (dense ws len bits).exec M) :
    {P : Phase (IntegerFairOriginal.run a hp) (4*IntegerOrdinaryOverhead.ordinary a hp+(L+(n+1)*D)) b //
      WordsBound P.exec M} :=
  let run := coreWithWords a hp low dense lowMem denseMem
  ⟨run.val.charge _,phaseCharge _ _ run.property⟩

theorem original_with_words {n D L b M : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (low : Low n L b) (dense : Dense n D b)
    (lowMem : ∀ q [NeZero q] l r fits len split small red, WordsBound (low q l r fits len split small red).exec M)
    (denseMem : ∀ ws len bits, WordsBound (dense ws len bits).exec M) :
    WordsBound (originalWithWords a hp low dense lowMem denseMem).val.exec M :=
  (originalWithWords a hp low dense lowMem denseMem).property

end PESS.ConcreteAllocatorTrackedWorkspace
