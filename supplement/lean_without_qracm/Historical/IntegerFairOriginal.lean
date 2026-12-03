import Historical.IntegerDenseFairRun
import Historical.IntegerMeasuredFair
import Historical.IntegerOriginalCosts

/-! End-to-end probability on original indices when every non-dyadic
classical choice may time out. Dense trial retries include the final
amplification. The low arm retains the native excess-sampler law. -/
namespace PESS.IntegerFairOriginal
open IntegerStructure IntegerHeadlineBudget IntegerHeadlineThreshold IntegerSmallRun IntegerSmallPlan
open DenseBin DenseAlgorithmLaw PivotAccess PaperSimpleSampler IntegerDenseRun IntegerWorstCaseRun

private def unpack (ws : List ℕ) (q : ℕ) (u : IntegerDenseRun.Pair (PaddedDense.padded ws q).length) :=
  PaddedDense.originalPair ws.length (List.ofFn (fun i => decide (i∈u.1)), List.ofFn (fun i => decide (i∈u.2)))

noncomputable def high (n q : ℕ) (ws : List ℕ) :=
  ModularBranchLaw.push ws q (IntegerDenseFairRun.run n (PaddedDense.padded ws q)) (fun o => o.map (unpack ws q))

private theorem high_wins (n q : ℕ) [NeZero q] (ws : List ℕ) (len : ws.length ≤ n)
    (small : (2^ws.length)^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈ws,x<q) (hi : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) ws)) :
    (2:ℝ)/3 ≤ success (high n q ws) := by
  let z := PaddedDense.padded ws q
  obtain ⟨one,two⟩ := IntegerHeadlinePadding.padded_ratios n q ws len small _
    (hi.trans (PaddedDense.modular_excess_le ws q red))
  have hs := IntegerDenseFairRun.success_of_ideal n z (IntegerDenseRun.run_success n z one two)
  unfold high
  rw [ModularBranchLaw.push_options_success _ _ _ _ rfl]
  · exact hs
  · intro u nz
    obtain ⟨ne,eq⟩ := IntegerDenseFairRun.sound n z u nz
    obtain ⟨x,y,neq,key⟩ := IntegerHeadlineMasks.encode_collision z u.1 u.2 ne eq
    exact ⟨_,rfl,PaddedDense.project ws q (NeZero.pos q) _ _ x y neq key⟩

private theorem rad (h : ℕ) : radius h≤h := by have z := (radius_bounds h).1; omega

noncomputable def joined (n q : ℕ) [NeZero q] (l r : List ℕ) :=
  QuantumUniformSolver.thenLaw
    (IntegerMeasuredFair.low l r q (radius l.length) (rad _) (2^block n (l++r).length))
    (high n q (l++r))

private theorem joined_ok (n q : ℕ) [NeZero q] (l r : List ℕ) (hql : q < 2^(l++r).length)
    (len : (l++r).length ≤ n) (small : (2^(l++r).length)^2 < 256*2^n*(2^budgetBits n)^2)
    (red : ∀x∈l++r,x<q) :
    (2:ℝ)/3 ≤ success (joined n q l r) ∧
    ∀ u, ¬PaddedDense.originalSolution (l++r) q (ModularBranchLaw.raw u) → (joined n q l r).weight (some u)=0 := by
  constructor
  · by_cases e : binaryExcess (residueWeights (q:=q) (l++r)) ≤ 2^(2*budgetBits n)
    · exact (IntegerMeasuredFair.clipped_success l r q _ (rad _) (budgetBits n) hql (Or.inr e)).trans
        (AlgorithmComposition.success_then_first ..)
    · have hi : (2^budgetBits n)^2 ≤ binaryExcess (residueWeights (q:=q) (l++r)) := by
        rw [← pow_mul,Nat.mul_comm]; exact le_of_not_ge e
      exact (high_wins n q (l++r) len small red hi).trans (AlgorithmComposition.success_then_second ..)
  · apply QuantumUniformSolver.thenLaw_support
    · apply IntegerMeasuredFair.low_invalid
    · apply ModularBranchLaw.push_invalid

noncomputable def smallLaw {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :=
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let h := (PaperModular.prefix_bounds p.key.positive p.key.fits).1
  let len := block n xs.length
  AlgorithmComposition.push (joined n p.key.q (xs.take len) (xs.drop len)) fun u =>
    p.key.liftPair (ModularOriginalMasks.indexSet h (ModularBranchLaw.raw u).1)
      (ModularOriginalMasks.indexSet h (ModularBranchLaw.raw u).2)

private theorem small_correct {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) :
    (2:ℝ)/3 ≤ success (smallLaw a hp hn hs) ∧ ∀ z, ¬Collision a z → (smallLaw a hp hn hs).weight (some z)=0 := by
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have lr : l++r=xs := List.take_append_drop ..
  obtain ⟨hl,fit,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ)) p.key.positive p.key.fits
  obtain ⟨win,sound⟩ := joined_ok n p.key.q l r (lr ▸ fit) (lr ▸ hl.trans p.len)
    (lr ▸ IntegerOriginalCosts.scope a hp hn hs) (lr ▸ red)
  constructor
  · rw [smallLaw,AlgorithmComposition.push_success]; exact win
  · apply AlgorithmComposition.push_support _ _ _ _ sound
    intro u good
    have hg : PaddedDense.originalSolution xs p.key.q (ModularBranchLaw.raw u) := lr ▸ good
    obtain ⟨ne,eq⟩ := ModularOriginalMasks.signed_solution (fun i => (p.weights i:ℤ)) p.key.fits _ hg
    apply p.key.valid _ _ ne
    apply (ZMod.natCast_eq_natCast_iff' ..).mp
    simpa only [value,Nat.cast_sum,Int.cast_natCast] using eq

noncomputable def largeLaw {n : ℕ} (a : Fin n → ℕ) :=
  IntegerLargeSchedule.run IntegerDenseFairRun.run a

noncomputable def run {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  if hn : 32≤n then
    if hs : Small a then smallLaw a hp hn hs else largeLaw a
  else pureLaw (IntegerFiniteRun.output a)

theorem correct {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (2:ℝ)/3 ≤ success (run a hp) ∧ ∀ z, ¬Collision a z → (run a hp).weight (some z)=0 := by
  unfold run
  split
  next hn =>
    split
    next hs => exact small_correct a hp hn hs
    next hs =>
      constructor
      · apply IntegerLargeSchedule.run_success _ _ a hp (lt_of_not_ge hs)
        exact fun n ws h₁ h₂ => IntegerDenseFairRun.success_of_ideal n ws (IntegerDenseRun.run_success n ws h₁ h₂)
      · intro z no
        exact Classical.byContradiction fun nz => no
          (IntegerLargeSchedule.run_sound _ IntegerDenseFairRun.sound a z nz)
  next hn =>
    have eq : IntegerWorstCaseRun.run a hp = pureLaw (IntegerFiniteRun.output a) := by
      simp only [IntegerWorstCaseRun.run,dite_eq_right hn]
    rw [←eq]
    exact IntegerWorstCaseRun.correct a hp

end PESS.IntegerFairOriginal
