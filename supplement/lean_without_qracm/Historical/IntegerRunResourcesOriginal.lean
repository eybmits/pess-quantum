import Historical.IntegerRunResourcesTrace

/-! Lift the stopped dense execution through the original input branch test,
the ordered key family, and the padded modular fallback. -/
namespace PESS.IntegerRunResources
open IntegerStructure IntegerVisibleFamily IntegerVisibleWidths IntegerHeadlineBudget
open IntegerSmallPlan IntegerSmallRun IntegerHeadlineThreshold DenseBin DenseAlgorithmLaw
open DenseAlgorithmTape QuantumUniformSolver
set_option maxHeartbeats 1500000

namespace Joint
variable {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

def weaken {p : Law (Option Y)} {k l : ℕ} (J : Joint Y p k) (hk : k≤l) : Joint Y p l :=
  ⟨J.Trace,J.finite,J.law,J.run,J.output,fun t => (J.bound t).trans hk⟩

/-- Preserve an existing output law when only the new component's work is
being counted. Used for the base case and to project the dense-only counter. -/
noncomputable def observe (p : Law (Option Y)) : Joint Y p 0 := by
  refine ⟨Option Y,inferInstance,p,fun y => (y,0),?_,fun _ => le_rfl⟩
  apply law_eq_of_expect
  intro f
  rw [DenseAlgorithmLaw.map_expect]

noncomputable abbrev fromLaw (p : Law (Option Y)) := observe p

theorem expect {p : Law (Option Y)} {k : ℕ} (J : Joint Y p k) (g : Option Y → ℝ) :
    @Law.expect _ J.finite J.law (fun t => g (J.run t).1)=p.expect g := by
  let _ := J.finite
  exact (DenseAlgorithmLaw.map_expect J.law _ g).symm.trans
    (congrArg (fun m : Law (Option Y) => m.expect g) J.output)

noncomputable def post {p : Law (Option Y)} {k : ℕ} (J : Joint Y p k)
    (f : Option Y → Option Z) : Joint Z (mapLaw p f) k := by
  let _ := J.finite
  refine ⟨J.Trace,J.finite,J.law,fun t => (f (J.run t).1,(J.run t).2),?_,J.bound⟩
  apply law_eq_of_expect
  intro g
  rw [DenseAlgorithmLaw.map_expect,DenseAlgorithmLaw.map_expect]
  exact J.expect (fun x => g (f x))

omit [DecidableEq Y] in
private theorem then_expect (p q : Law (Option Y)) (g : Option Y → ℝ) :
    (thenLaw p q).expect g = p.expect (fun x => match x with
      | none => q.expect g | some y => g (some y)) := by
  simp only [Law.expect,Fintype.sum_option,thenLaw,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc]
  ring

noncomputable def thenDo {p q : Law (Option Y)} {k l : ℕ} (A : Joint Y p k) (B : Joint Y q l) :
    Joint Y (thenLaw p q) (k+l) := by
  classical
  let _ := A.finite
  let _ := B.finite
  let law := bindLaw A.law (fun t => mapLaw B.law (fun u => (t,u)))
  let exec (tu : A.Trace × B.Trace) : Option Y × ℕ :=
    match (A.run tu.1).1 with
    | some y => (some y,(A.run tu.1).2)
    | none => ((B.run tu.2).1,(A.run tu.1).2+(B.run tu.2).2)
  refine ⟨_,inferInstance,law,exec,?_,?_⟩
  · apply law_eq_of_expect
    intro g
    rw [DenseAlgorithmLaw.map_expect,then_expect,←A.expect]
    simp only [law,bind_expect,DenseAlgorithmLaw.map_expect]
    congr 1
    funext t
    cases h : (A.run t).1 with
    | some y => simp [exec,h,Law.expect_const]
    | none => simpa only [exec,h] using B.expect g
  · intro tu
    have a := A.bound tu.1
    have b := B.bound tu.2
    simp only [exec]
    split <;> dsimp only <;> omega

noncomputable def sequence {A : Type} (xs : List A) (law : A → Law (Option Y)) (k : ℕ)
    (step : ∀ x∈xs, Joint Y (law x) k) :
    Joint Y (AlgorithmComposition.schedule (xs.map law)) (xs.length*k) := by
  induction xs with
  | nil => exact (observe failLaw).weaken (by simp)
  | cons x xs ih =>
    exact ((step x (by simp)).thenDo (ih (fun y hy => step y (by simp [hy])))).weaken
      (by simp [Nat.succ_mul,Nat.add_comm])

end Joint

def keyLimit (n : ℕ) := repeatFactor (maxLen n)*(armFactor n*2^budgetBits n)

theorem keyLimit_eq (n : ℕ) : (n+1)*keyLimit n=densePolynomial.eval n*2^budgetBits n := by
  rw [poly_eval]; simp only [keyLimit,Nat.mul_assoc]

noncomputable def keyJoint (n : ℕ) (ws : List ℕ) (hl : ws.length≤maxLen n)
    (hb : ws.sum.size≤maxLen n) : Joint _ (IntegerDenseRun.run n ws) (keyLimit n) :=
  (denseJoint n ws hl hb).weaken (Nat.mul_le_mul_right _ (reps_le n ws hl hb))

noncomputable def largeJoint {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    Joint (IntegerWorstCaseRun.Pair n) (IntegerLargeRun.run a) (densePolynomial.eval n*2^budgetBits n) := by
  let run := IntegerLargeSchedule.arm IntegerDenseRun.run (n:=n)
  have each (c : Candidate n) (hc : c ∈ family a) : Joint _ (run c) (keyLimit n) := by
    have ⟨hl,_⟩ := family_spec a c hc
    have hb := family_span_bits a hp c hc
    have J := keyJoint n (List.ofFn c.weight)
      ((List.length_ofFn.trans_le hl).trans (by unfold maxLen; omega))
      (hb.trans (by unfold maxLen; omega))
    exact J.post _
  exact (Joint.sequence (family a) run (keyLimit n) each).weaken
    ((Nat.mul_le_mul_right _ (family_length a)).trans_eq (keyLimit_eq n))

private theorem rad_le (m : ℕ) : radius m ≤ m := by have := (radius_bounds m).1; omega

abbrev LowAt {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) (hn : 32≤n) (hs : Small a) (K : ℕ) :=
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  Joint (ModularBranchLaw.Witness (l++r))
    (ModularBranchLaw.low l r p.key.q (radius l.length) (rad_le l.length) (2^block n (l++r).length)) K

private noncomputable def paddedJoint (n q : ℕ) (xs : List ℕ)
    (len : xs.length≤n) (hq : q<2^xs.length) (red : ∀ a∈xs,a<q) :
    Joint _ (IntegerSmallPadded.run n q xs) (keyLimit n) := by
  obtain ⟨hl,hb⟩ := IntegerSmallResources.padded_dimensions n q xs len hq red
  exact (keyJoint n (PaddedDense.padded xs q) (hl.trans (by unfold maxLen; omega)) hb).post _

noncomputable def smallJoint {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (hn : 32≤n) (hs : Small a) (K : ℕ) (L : LowAt a hp hn hs K) :
    Joint _ (IntegerSmallRun.run a hp hn hs) (K+densePolynomial.eval n*2^budgetBits n) := by
  let p := make a hp (window_ok a hn hs)
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  let xs := ModularOriginalMasks.words p.key.q (fun i => (p.weights i:ℤ))
  let l := xs.take (block n xs.length)
  let r := xs.drop (block n xs.length)
  have join : l++r = xs := List.take_append_drop ..
  obtain ⟨hl,hq,_,red⟩ := ModularOriginalMasks.reduced_prefix (fun i => (p.weights i:ℤ))
    p.key.positive p.key.fits
  have pad := paddedJoint n p.key.q (l++r) (join ▸ hl.trans p.len) (join ▸ hq) (join ▸ red)
  have joined : Joint _ (IntegerSmallPrefix.joinedRun n p.key.q l r) (K+keyLimit n) := L.thenDo pad
  have pref : Joint _ (IntegerSmallPrefix.prefixRun n p.key.q p.weights p.key.fits) (K+keyLimit n) := joined.post _
  exact (pref.post _).weaken (Nat.add_le_add_left
    ((Nat.le_mul_of_pos_left (keyLimit n) (Nat.succ_pos n)).trans_eq (keyLimit_eq n)) K)

/-- Supply the native low-branch trace at its actual parameters. Every other
counted operation belongs to the stopped dense trials on the visible keys. -/
noncomputable def originalJoint {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (K : ℕ) (low : ∀ (hn : 32≤n) (hs : Small a), LowAt a hp hn hs K) :
    Joint (IntegerWorstCaseRun.Pair n) (IntegerWorstCaseRun.run a hp)
      (K+densePolynomial.eval n*2^budgetBits n) := by
  unfold IntegerWorstCaseRun.run
  split
  next hn =>
    split
    next hs => exact smallJoint a hp hn hs K (low hn hs)
    next => exact (largeJoint a hp).weaken (Nat.le_add_left ..)
  next => exact (Joint.observe _).weaken (Nat.zero_le _)

noncomputable def originalDenseJoint {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    Joint (IntegerWorstCaseRun.Pair n) (IntegerWorstCaseRun.run a hp)
      (densePolynomial.eval n*2^budgetBits n) :=
  (originalJoint a hp 0 (fun _ _ => Joint.observe _)).weaken (by simp)

end PESS.IntegerRunResources
