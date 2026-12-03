import Historical.IntegerSmallResources
import Historical.NoReadSchedule

/-! Native-sampler accounting for the QRACM-free integer solver. Classical
sampling, validation and decoding preserve their original laws and contribute
no operations to this quantum-only counter. -/
namespace PESS.IntegerQuantumSchedule
open HybridExecution DenseBin DenseAlgorithmLaw DenseAlgorithmTape PaperNoReadSchedule
open PivotAccess SmallSchedule QuantumUniformSolver PaperBirthday DenseAlgorithmRejection ProbabilisticControl

noncomputable section
open Classical

/-- Embeds an ordinary classical experiment in the quantum-cost projection. -/
def classicalStep {A : Type} [Fintype A] (p : Law A) : Execution A := Execution.atom p [] Usage.empty

structure Bound {A : Type} (e : Execution A) (cost bits : ℕ) : Prop where
  work : e.WorkBound (cost:ℝ)
  space : e.SpaceBound bits 0
  reads : Zero e

theorem classical_bound {A : Type} [Fintype A] (p : Law A) (bits cost : ℕ) :
    Bound (classicalStep p) cost bits :=
  ⟨fun h => by change ((0:ℕ):ℝ)≤cost; simp,fun _ => Usage.empty_space _ _,fun _ => rfl⟩

theorem bound_map {A B : Type} (e : Execution A) (f : A → B) {cost bits : ℕ}
    (h : Bound e cost bits) : Bound (e.mapped f) cost bits := ⟨h.work,h.space,h.reads⟩

theorem bound_follow {A : Type} [Fintype A] (a b : Execution (Option A)) {u v bits : ℕ}
    (ha : Bound a u bits) (hb : Bound b v bits) : Bound (a.followed b) (u+v) bits :=
  ⟨by simpa only [Nat.cast_add] using Execution.followed_workBound _ _ _ _ (Nat.cast_nonneg _) ha.work hb.work,
   Execution.followed_space _ _ _ _ ha.space hb.space,zero_follow _ _ ha.reads hb.reads⟩

theorem bound_repeat {A : Type} [Fintype A] (a : Execution (Option A)) {u bits : ℕ}
    (ha : Bound a u bits) (k : ℕ) : Bound (a.repeated k) (k*u) bits :=
  ⟨by simpa only [Nat.cast_mul] using Execution.repeated_workBound _ k _ (Nat.cast_nonneg _) ha.work,
   Execution.repeated_space _ _ _ _ ha.space,zero_repeat _ ha.reads _⟩

variable (ws os : List ℕ) (q d : ℕ) [NeZero q]
abbrev coefficient := residueWeights (q:=q) (ws++os)
abbrev cap (B : ℕ) := NativeSamplerCost.attemptCap (fun _ : Fin (ws++os).length => 2) (coefficient ws os q) B

private def stage (hd : d≤ws.length) (B : ℕ) (pos : 0<B) : Execution (Option (History ws q d)) := by
  letI := ConcretePrimes.nonempty (Nat.choose_pos hd)
  let source := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) (coefficient ws os q) B pos
  let tape := firstPrimeLaw (P ws d) (pr ws d) (4000*w ws d)
  exact source.bind (fun o => (classicalStep tape).mapped fun z =>
    let h : History ws q d := ⟨o,z⟩
    if IntegerSmallResources.accepted ws os q d h then some h else none)

private theorem mixed_expect {A T : Type} [Fintype A] [Fintype T]
    (p : Law A) (l : Law T) (f : (Σ _ : A,T) → ℝ) :
    (mixedTrial (fun _ : A => T) p (fun _ => l)).expect f =
      p.expect (fun a => l.expect fun t => f ⟨a,t⟩) := by
  simp only [Law.expect,mixedTrial,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

private theorem stage_output (hd : d≤ws.length) (B : ℕ) (pos : 0<B) :
    letI := ConcretePrimes.nonempty (Nat.choose_pos hd)
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2) (coefficient ws os q) B pos
    let L := firstPrimeLaw (P ws d) (pr ws d) (4000*w ws d)
    (stage ws os q d hd B pos).output = validatedDraw
      (mixedTrial (fun _ : Option (ZMod q) => FirstDraw (P ws d) (4000*w ws d)) E.output (fun _ => L))
      (valid ws os q d) := by
  dsimp only
  unfold stage
  rw [Execution.bind_output]
  simp only [Execution.mapped_output,classicalStep,Execution.atom_output]
  apply law_eq_of_expect
  intro f
  rw [bind_expect,validated_expect,mixed_expect]
  congr 1
  funext o
  rw [DenseAlgorithmLaw.map_expect]
  congr 1
  funext z
  by_cases h : valid ws os q d ⟨o,z⟩ <;> simp [IntegerSmallResources.accepted_iff,h]


private theorem stage_bound (hd : d≤ws.length) (B : ℕ) (pos : 0<B) (bits : ℕ)
    (localBound : Bound (NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (coefficient ws os q) B pos) (cap ws os q B) bits) :
    Bound (stage ws os q d hd B pos) (cap ws os q B) bits := by
  unfold stage
  constructor
  · rw [←add_zero ((cap ws os q B:ℕ):ℝ)]
    apply Execution.bind_workBound _ _ _ _ localBound.work
    exact fun _ _ => by change ((0:ℕ):ℝ) ≤ 0; norm_num
  · exact Execution.bind_space _ _ _ _ localBound.space (fun _ _ => Usage.empty_space _ _)
  · exact zero_bind _ _ localBound.reads (fun _ _ => rfl)

def arm (hd : d≤ws.length) (B : ℕ) : Execution (Option (History ws q d)) :=
  if pos : 0<B then (stage ws os q d hd B pos).repeated 64 else classicalStep failLaw

theorem arm_output (hd : d≤ws.length) (B : ℕ) : (arm ws os q d hd B).output=SmallSchedule.arm ws os q d hd B := by
  unfold arm SmallSchedule.arm
  split
  next pos => rw [Execution.repeated_output,stage_output]; rfl
  next => exact Execution.atom_output .. 

def schedule (hd : d≤ws.length) : List ℕ → Execution (Option (History ws q d))
  | [] => classicalStep failLaw
  | B::bs => (arm ws os q d hd B).followed (schedule hd bs)

theorem schedule_output (hd : d≤ws.length) (bs : List ℕ) :
    (schedule ws os q d hd bs).output = SmallSchedule.run ws os q d hd bs := by
  induction bs with
  | nil => exact Execution.atom_output ..
  | cons b bs ih => rw [schedule,Execution.followed_output,arm_output,ih]; rfl

theorem schedule_bound (hd : d≤ws.length) (bs : List ℕ) (bits : ℕ)
    (costs : ∀ b∈bs,∀ pos : 0<b,Bound (NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (coefficient ws os q) b pos) (cap ws os q b) bits) :
    Bound (schedule ws os q d hd bs) ((bs.map fun b => 64*cap ws os q b).sum) bits := by
  induction bs with
  | nil => exact classical_bound _ _ _
  | cons b bs ih =>
    apply bound_follow
    · unfold arm
      split
      next pos => exact bound_repeat _ (stage_bound ws os q d hd b pos bits (costs b (by simp) pos)) 64
      next => exact classical_bound _ _ _
    · exact ih (fun v hv => costs v (List.mem_cons_of_mem b hv))

end
end PESS.IntegerQuantumSchedule
