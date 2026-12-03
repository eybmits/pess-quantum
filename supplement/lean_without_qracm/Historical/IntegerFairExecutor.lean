import Historical.IntegerRankTickets
import Historical.IntegerFairBits
import Historical.IntegerRunResourcesTrace
import PESS.HybridSequential

/-! Full-ticket implementation of a capped ordinary rank query. Every
reached query reserves its complete fair-bit tape, including timeouts.
Subsequent operations are reached only after the measured rank succeeds. -/
namespace PESS.IntegerFairExecutor
open IntegerFairProgram IntegerRankControl IntegerRankDraw HybridExecution
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape DenseAlgorithmRejection
open IntegerRunResources
noncomputable section
open Classical

def ordinary {A : Type} [Fintype A] (p : Law A) (ops : ℕ) : Execution A :=
  Execution.atom p [] {classicalOps := ops}

theorem ordinary_output {A : Type} [Fintype A] [DecidableEq A] (p : Law A) (ops : ℕ) :
    (ordinary p ops).output=p := Execution.atom_output ..

theorem ordinary_work {A : Type} [Fintype A] (p : Law A) (ops : ℕ) :
    (ordinary p ops).WorkBound (ops:ℝ) := fun _ => le_rfl

def stopBind {A B : Type} [Fintype A] [Fintype B] (p : Law (Option A)) (f : A → Law (Option B)) :=
  bindLaw p (fun o => match o with | none => pureLaw none | some a => f a)

def after {A B : Type} [Fintype A] [Fintype B] (e : Execution (Option A))
    (f : A → Execution (Option B)) :=
  e.bind fun o => match o with | none => ordinary (pureLaw none) 0 | some a => f a

theorem after_output {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : Execution (Option A)) (f : A → Execution (Option B)) :
    (after e f).output=stopBind e.output (fun a => (f a).output) := by
  rw [after,Execution.bind_output]
  unfold stopBind
  congr 1
  funext o
  cases o with
  | none => exact ordinary_output .. 
  | some a => rfl

theorem after_work {A B : Type} [Fintype A] [Fintype B] (e : Execution (Option A))
    (f : A → Execution (Option B)) (x y : ℕ) (h : e.WorkBound (x:ℝ)) (bound : ∀ a,(f a).WorkBound (y:ℝ)) :
    (after e f).WorkBound ((x+y:ℕ):ℝ) := by
  rw [Nat.cast_add]
  apply Execution.bind_workBound _ _ _ _ h
  intro o
  cases o with
  | some a => exact bound a
  | none => intro z; change ((0:ℕ):ℝ)≤y; simp

/-- The execution records the actual bounded tape of random words and maps
its first accepted rank using the same decoder as rankLaw. -/
def rank (m calls : ℕ) :=
  let t := rejectionCap calls
  (ordinary (tapeLaw (IntegerRankTickets.wordLaw m.size) t) (t*m.size)).mapped
    fun h => (IntegerRankTickets.scan m h).1

theorem rank_output (m calls : ℕ) : (rank m calls).output=rankLaw m (rejectionCap calls) := by
  unfold rank rankLaw draw
  rw [Execution.mapped_output,ordinary_output,IntegerRankTickets.word_law]
  simp only [IntegerRankTickets.scan_value]
  apply law_eq_of_expect
  intro f
  rw [DenseAlgorithmLaw.map_expect,DenseAlgorithmLaw.map_expect,DenseAlgorithmLaw.map_expect]

def execute {A : Type} [Fintype A] (calls : ℕ) : {d : ℕ} → Program A d → Execution (Option A)
  | _,.ret x => ordinary (pureLaw (some x)) 0
  | _,.rank m _ next => after (rank m calls) (fun i => execute calls (next i))

theorem output {A : Type} [Fintype A] [DecidableEq A] (calls : ℕ) {d : ℕ} (p : Program A d) :
    (execute calls p).output=fairLaw calls p := by
  induction p with
  | ret a => exact ordinary_output ..
  | rank m pos next ih =>
    simp only [execute,after_output,rank_output,stopBind,ih,fairLaw]
    congr 1
    funext o
    cases o <;> rfl

theorem work {A : Type} [Fintype A] (calls : ℕ) {d : ℕ} (p : Program A d) :
    (execute calls p).WorkBound (bitCap calls p:ℝ) := by
  induction p with
  | ret a => exact ordinary_work _ _
  | rank m pos next ih =>
    apply after_work _ _ _ _ (fun _ => le_rfl)
    intro i h
    exact (ih i h).trans (by exact_mod_cast (Finset.le_sup (f:=fun i => bitCap calls (next i)) (Finset.mem_univ i)))

theorem fair_bind {A B : Type} [Fintype A] [Fintype B] (calls : ℕ) {d e : ℕ} (p : Program A d)
    (f : A → Program B e) :
    fairLaw calls (IntegerFairProgram.bind f p)=stopBind (fairLaw calls p) (fun a => fairLaw calls (f a)) := by
  apply law_eq_of_expect
  intro g
  induction p with
  | ret a => simp [IntegerFairProgram.bind,fairLaw,stopBind,bind_expect,pure_expect]
  | rank m pos next ih =>
    simp only [IntegerFairProgram.bind,fairLaw,stopBind,bind_expect]
    apply congrArg (rankLaw m (rejectionCap calls)).expect
    funext o
    cases o with
    | none => simp [pure_expect]
    | some i => simpa only [stopBind,bind_expect] using ih i

theorem fair_map {A B : Type} [Fintype A] [Fintype B] (calls : ℕ) {d : ℕ} (p : Program A d)
    (f : A → B) : fairLaw calls (mapped f p) =
      stopBind (fairLaw calls p) (fun a => pureLaw (some (f a))) := by
  apply law_eq_of_expect
  intro g
  induction p with
  | ret a => simp [mapped,fairLaw,stopBind,bind_expect,pure_expect]
  | rank m pos next ih =>
    simp only [mapped,fairLaw,stopBind,bind_expect]
    apply congrArg (rankLaw m (rejectionCap calls)).expect
    funext o
    cases o with
    | none => simp [pure_expect]
    | some i => simpa only [stopBind,bind_expect] using ih i

def OrdinaryOnly {A : Type} (e : Execution A) :=
  ∀ h,(e.usage h).nativeEvents=0 ∧ (e.usage h).activeBits=0 ∧ (e.usage h).tableReads=0

theorem ordinary_only {A : Type} [Fintype A] (p : Law A) (c : ℕ) : OrdinaryOnly (ordinary p c) :=
  fun _ => ⟨rfl,rfl,rfl⟩

theorem after_only {A B : Type} [Fintype A] [Fintype B] (e : Execution (Option A))
    (f : A → Execution (Option B)) (he : OrdinaryOnly e) (hf : ∀ a,OrdinaryOnly (f a)) :
    OrdinaryOnly (after e f) := by
  intro h
  obtain ⟨h₁,h₂,h₃⟩ := he h.1
  let g (o : Option A) := match o with | none => ordinary (pureLaw none) 0 | some a => f a
  have hg (o : Option A) : OrdinaryOnly (g o) := by
    cases o with
    | none => exact ordinary_only (pureLaw (none : Option B)) 0 
    | some a => exact hf a
  obtain ⟨g₁,g₂,g₃⟩ := hg (e.flow.result h.1) h.2
  change ((e.usage h.1).thenUse ((g (e.flow.result h.1)).usage h.2)).nativeEvents=0 ∧ _
  exact ⟨by simp [Usage.thenUse,h₁,g₁],by change max _ ((g _).usage h.2).activeBits=0; simp [h₂,g₂],
    by change _+((g _).usage h.2).tableReads=0; simp [h₃,g₃]⟩

theorem only {A : Type} [Fintype A] (calls : ℕ) {d : ℕ} (p : Program A d) : OrdinaryOnly (execute calls p) := by
  induction p with
  | ret a => exact ordinary_only (pureLaw (some a)) 0 
  | rank m pos next ih =>
    exact after_only (rank m calls) _ (fun _ => ⟨rfl,rfl,rfl⟩) ih

theorem repeated_only {A : Type} [Fintype A] (e : Execution (Option A)) (he : OrdinaryOnly e) (k : ℕ) :
    OrdinaryOnly (e.repeated k) := by
  intro h
  change (Execution.retryUsage e h).nativeEvents=0 ∧ (Execution.retryUsage e h).activeBits=0 ∧ (Execution.retryUsage e h).tableReads=0
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨v,rest⟩ := h
    obtain ⟨a,b,c⟩ := he v
    obtain ⟨x,y,z⟩ := ih rest
    simp only [Execution.retryUsage]
    split <;> simp [Usage.thenUse,Usage.empty,a,b,c,x,y,z]

def joint {A : Type} [Fintype A] [DecidableEq A] (e : Execution (Option A)) (p : Law (Option A))
    (eq : e.output=p) (k : ℕ) (cost : e.WorkBound (k:ℝ)) : Joint A p k :=
  ⟨e.History,e.flow.finite,e.flow.law,fun h => (e.flow.result h,(e.usage h).work),eq,
   fun h => by exact_mod_cast cost h⟩

end
end PESS.IntegerFairExecutor
