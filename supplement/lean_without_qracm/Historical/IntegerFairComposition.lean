import Historical.IntegerFairOriginal
import Historical.IntegerOrdinaryOverhead
import Historical.IntegerQuantumSchedule

/-! Compose a costed physical low-excess execution and costed physical dense
executions, using only the input branch decision and visible candidate family.
The final prepend is a conservative charge for the separate ordinary
preparation, short-relation and witness conversion routines. -/
namespace PESS.IntegerFairComposition
open HybridExecution IntegerStructure IntegerSmallPlan IntegerSmallRun IntegerHeadlineThreshold IntegerHeadlineBudget
open IntegerFairOriginal DenseBin DenseAlgorithmLaw IntegerRunResources IntegerVisibleFamily IntegerVisibleWidths
open QuantumUniformSolver Polynomial
noncomputable section
open Classical

structure Phase {A : Type} [Fintype A] [DecidableEq A] (p : Law (Option A)) (K b : ℕ) where
  exec : Execution (Option A)
  output : exec.output = p
  work : exec.WorkBound (K:ℝ)
  quantum : ∀ h, (exec.usage h).activeBits≤b ∧ (exec.usage h).tableReads=0

namespace Phase
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {p q : Law (Option A)} {K H b : ℕ}

def relax (P : Phase p K b) {L : ℕ} (h : K≤L) : Phase p L b :=
  ⟨P.exec,P.output,fun u => (P.work u).trans (by exact_mod_cast h),P.quantum⟩

def fixed (z : Option A) (b : ℕ) : Phase (pureLaw z) 0 b :=
  ⟨Execution.atom (pureLaw z) [] Usage.empty,Execution.atom_output ..,fun _ => by exact le_rfl,
   fun _ => ⟨Nat.zero_le _,rfl⟩⟩

def post (P : Phase p K b) (f : Option A → Option B) : Phase (mapLaw p f) K b :=
  ⟨P.exec.mapped f,by rw [Execution.mapped_output,P.output],P.work,P.quantum⟩

def follow (P : Phase p K b) (Q : Phase q H b) : Phase (thenLaw p q) (K+H) b := by
  refine ⟨P.exec.followed Q.exec,by rw [Execution.followed_output,P.output,Q.output],?_,?_⟩
  · simpa only [Nat.cast_add] using Execution.followed_workBound P.exec Q.exec K H (Nat.cast_nonneg _) P.work Q.work
  · intro h
    rcases h with ⟨u,v⟩
    obtain ⟨hp,rp⟩ := P.quantum u
    obtain ⟨hq,rq⟩ := Q.quantum v
    cases e : P.exec.flow.result u <;> simp [Execution.followed,e,Usage.thenUse,Usage.empty,hp,hq,rp,rq]

def charge (P : Phase p K b) (W : ℕ) : Phase p (W+K) b := by
  let cost : Usage := {classicalOps := W}
  refine ⟨P.exec.prepend [] cost,P.output,?_,?_⟩
  · intro u
    change (((cost.thenUse (P.exec.usage u)).work:ℕ):ℝ) ≤ _
    rw [Usage.work_thenUse,Nat.cast_add,Nat.cast_add]
    simpa [cost,Usage.work] using add_le_add (le_refl (W:ℝ)) (P.work u)
  · exact fun u => by simpa [Execution.prepend,Usage.thenUse,cost] using P.quantum u

def sequence {T : Type} (xs : List T) (law : T → Law (Option A)) (K b : ℕ)
    (each : ∀ x∈xs,Phase (law x) K b) :
    Phase (AlgorithmComposition.schedule (xs.map law)) (xs.length*K) b := by
  induction xs with
  | nil => exact ⟨Execution.atom (failLaw (α:=A)) [] Usage.empty,Execution.atom_output ..,fun _ => by change ((Usage.empty.work:ℕ):ℝ)≤((List.length ([]:List T)*K:ℕ):ℝ); simp [Usage.work_empty],fun _ => ⟨Nat.zero_le _,rfl⟩⟩
  | cons x xs ih =>
    exact ((each x (by simp)).follow (ih (fun y hy => each y (List.mem_cons_of_mem _ hy)))).relax
      (by simp [Nat.succ_mul,Nat.add_comm])

end Phase

theorem rad_le (m : ℕ) : radius m ≤ m := by have := (radius_bounds m).1; omega

abbrev Dense (n D b : ℕ) :=
  ∀ (ws : List ℕ), ws.length≤maxLen n → ws.sum.size≤maxLen n →
    Phase (IntegerDenseFairRun.run n ws) D b

abbrev Low (n L b : ℕ) :=
  ∀ (q : ℕ) [NeZero q] (l r : List ℕ), q<2^(l++r).length →
    (l++r).length≤n → l.length=min (l.length+r.length) (2*budgetBits n) →
    (2^(l.length+r.length))^2<256*2^n*(2^budgetBits n)^2 → (∀ x∈l++r,x<q) →
    Phase (IntegerMeasuredFair.low l r q (radius l.length) (rad_le _) (2^block n (l++r).length)) L b

def large {n D b : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (dense : Dense n D b) :
    Phase (largeLaw a) ((n+1)*D) b := by
  let law := IntegerLargeSchedule.arm IntegerDenseFairRun.run (n:=n)
  apply (Phase.sequence (family a) law D b ?_).relax (Nat.mul_le_mul_right _ (family_length a))
  intro c hc
  have len := (family_spec a c hc).1
  have bits := family_span_bits a hp c hc
  exact (dense (List.ofFn c.weight) ((List.length_ofFn.trans_le len).trans (by unfold maxLen; omega))
    (bits.trans (by unfold maxLen; omega))).post _

def small {n D L b : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a)
    (low : Low n L b) (dense : Dense n D b) :
    Phase (smallLaw a hp hn hs) (L+D) b := by
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have lr : l++r=xs := List.take_append_drop ..
  obtain ⟨hl,fits,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ)) p.key.positive p.key.fits
  have len : (l++r).length≤n := lr ▸ hl.trans p.len
  have fit : p.key.q<2^(l++r).length := lr ▸ fits
  have reduced : ∀ x∈l++r,x<p.key.q := lr ▸ red
  have add : l.length+r.length=xs.length := by simpa only [List.length_append] using congrArg List.length lr
  have split : l.length=min (l.length+r.length) (2*budgetBits n) := by
    rw [add]; exact List.length_take.trans (min_eq_left (min_le_left ..))
  have lo := low p.key.q l r fit len split (add ▸ IntegerOriginalCosts.scope a hp hn hs) reduced
  obtain ⟨zl,zb⟩ := IntegerSmallResources.padded_dimensions n p.key.q (l++r) len fit reduced
  let hi : Phase (high n p.key.q (l++r)) D b := (dense _ (zl.trans (by unfold maxLen; omega)) zb).post _
  exact (lo.follow hi).post _

def core {n D L b : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (low : Low n L b) (dense : Dense n D b) : Phase (IntegerFairOriginal.run a hp) (L+(n+1)*D) b := by
  by_cases hn : 32≤n
  · by_cases test : (IntegerInputWork.decideSmall a).1=true
    · have hs := (IntegerInputWork.decideSmall_value a).1 test
      rw [IntegerFairOriginal.run,dite_eq_left hn,dite_eq_left hs]
      exact (small a hp hn hs low dense).relax (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) _)
    · have hs := fun h => test ((IntegerInputWork.decideSmall_value a).2 h)
      rw [IntegerFairOriginal.run,dite_eq_left hn,dite_eq_right hs]
      exact (large a hp dense).relax (Nat.le_add_left ..)
  · rw [IntegerFairOriginal.run,dite_eq_right hn,← IntegerFiniteWork.run_value]
    exact (Phase.fixed _ b).relax (Nat.zero_le _)

/-- Four passes cover constructing the chosen keys, both invocations of the
dense short tests during amplification, and checking the returned masks. -/
def original {n D L b : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (low : Low n L b) (dense : Dense n D b) :
    Phase (IntegerFairOriginal.run a hp) (4*IntegerOrdinaryOverhead.ordinary a hp+(L+(n+1)*D)) b :=
  (core a hp low dense).charge (4*IntegerOrdinaryOverhead.ordinary a hp)

theorem certify (lowP denseP bitsP : ℕ[X])
    (lo : ∀ n, Low n (lowP.eval n*2^budgetBits n) (bitsP.eval n))
    (hi : ∀ n, Dense n (denseP.eval n*2^budgetBits n) (bitsP.eval n))
    {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let E := (original a hp (lo n) (hi n)).exec
    E.output=IntegerFairOriginal.run a hp ∧
    (2:ℝ)/3 ≤ success E.output ∧
    (∀ z, ¬IntegerWorstCaseRun.Collision a z → E.output.weight (some z)=0) ∧
    E.WorkBound (((4*IntegerOrdinaryOverhead.polynomial+lowP+(X+1)*denseP).eval n*2^budgetBits n:ℕ):ℝ) ∧
    (∀ h, (E.usage h).activeBits≤bitsP.eval n ∧ (E.usage h).tableReads=0) := by
  let P := original a hp (lo n) (hi n)
  obtain ⟨s,v⟩ := IntegerFairOriginal.correct a hp
  have bound := Nat.mul_le_mul_left 4 (IntegerOrdinaryOverhead.bounded a hp)
  dsimp only
  refine ⟨P.output,?_,?_,?_,P.quantum⟩
  · change _ ≤ success P.exec.output; rwa [P.output]
  · change ∀ z, _ → P.exec.output.weight (some z)=0; rwa [P.output]
  intro h
  apply (P.work h).trans
  exact_mod_cast (show 4*IntegerOrdinaryOverhead.ordinary a hp+_≤_ from
    (Nat.add_le_add_right bound _).trans_eq (by
      simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat,Nat.add_mul]; ring))

end
end PESS.IntegerFairComposition
