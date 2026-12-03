import Historical.ConcretePrimes

/-! The QRACM-free small-deficit experiment with an input-independent list
of dyadic guesses and a concrete sieve. All supported stopping histories
contain a pair verified against the original modular weights. -/
namespace PESS.SmallSchedule
open scoped BigOperators
open PivotAccess PaperBirthday PaperSimpleSampler DenseBin ProbabilisticControl
open DenseAlgorithmRejection QuantumUniformSolver PESSProof.Dictionary

variable (ws os : List ℕ) (q d : ℕ) [NeZero q]

abbrev sphereSize := ws.length.choose d
abbrev P := ConcretePrimes.pool (sphereSize ws d)
abbrev pr := ConcretePrimes.primality (sphereSize ws d)
abbrev w := ConcretePrimes.multiplicity (sphereSize ws d) ws.sum.size
abbrev History := Σ _ : Option (ZMod q), FirstDraw (P ws d) (4000*w ws d)
def valid (h : History ws q d) :=
  ∃ xy, afterSample ws os d (w ws d) (P ws d) (pr ws d) h.2 h.1 = some xy ∧
    PivotAccess.validPair ws os (residue q) xy

noncomputable def arm (hd : d≤ws.length) (B : ℕ) : Law (Option (History ws q d)) := by
  let _ := ConcretePrimes.nonempty (Nat.choose_pos hd)
  if pos : 0<B then
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)) B pos
    let p := mixedTrial (fun _ : Option (ZMod q) => FirstDraw (P ws d) (4000*w ws d)) E.output
      (fun _ => firstPrimeLaw (P ws d) (pr ws d) (4000*w ws d))
    exact cappedReject p (valid ws os q d) 64
  else exact failLaw

private theorem arm_sound (hd : d≤ws.length) (B : ℕ) (z : History ws q d)
    (bad : ¬valid ws os q d z) : (arm ws os q d hd B).weight (some z)=0 := by
  unfold arm
  split
  · apply capped_support _ _ _ _ bad
  · rfl

noncomputable def run (hd : d≤ws.length) : List ℕ → Law (Option (History ws q d))
  | [] => failLaw
  | b::bs => thenLaw (arm ws os q d hd b) (run hd bs)

private theorem failure (hd : d≤ws.length) (bs : List ℕ) (B : ℕ) (inside : B∈bs) :
    (run ws os q d hd bs).weight none ≤ (arm ws os q d hd B).weight none := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp inside with rfl|mem
    · exact thenLaw_failure_le_first .. 
    · exact (thenLaw_failure_le_second ..).trans (ih mem)

theorem support (hd : d≤ws.length) (bs : List ℕ) :
    ∀ z, ¬valid ws os q d z → (run ws os q d hd bs).weight (some z)=0 := by
  induction bs with
  | nil => intro z _; rfl
  | cons b bs ih => exact thenLaw_support _ _ _ (arm_sound ws os q d hd b) ih

/-- The caller supplies a maximum deficit, not the true deficit or the
successful guess. Even above the threshold every returned pair is valid. -/
theorem bounded (hd : d≤ws.length) (ok : balancedTest ws d=none)
    (hq : q<2^(ws++os).length) (Fmax : ℕ)
    (small : binaryExcess (residueWeights (q:=q) (ws++os))≤Fmax) :
    let bs := guessSchedule Fmax
    let E := run ws os q d hd bs
    (2:ℝ)/3 ≤ ∑ z,E.weight (some z) ∧
    (∀ z,E.weight (some z)≠0 → valid ws os q d z) ∧
    bs.length=Fmax.log2+2 ∧ (∀ b∈bs, 0<b ∧ b≤2*Fmax) := by
  let a := residueWeights (q:=q) (ws++os)
  let f := ExcessFourier.boxSum (fun _ : Fin (ws++os).length => 2) a
  have hcard : Fintype.card (∀ _ : Fin (ws++os).length,Fin 2)=2^(ws++os).length := by simp
  have pos : 0<binaryExcess a := IdealSampler.excess_pos_of_pigeonhole f (hcard ▸ hq)
  have hMax : 0<Fmax := pos.trans_le small
  obtain ⟨B,hmem,hB,lo,hi⟩ := guessSchedule_has_correct_scale Fmax (binaryExcess a) pos small
  have hg := ConcretePrimes.sampled ws os q d B hq hB lo hi ok hd
  have ht : (2:ℝ)/3 ≤ ∑ z,(arm ws os q d hd B).weight (some z) := by
    dsimp only at hg
    simp only [arm,dite_eq_left hB]
    unfold valid
    with_unfolding_all exact hg
  have fn := failure ws os q d hd _ B hmem
  dsimp only
  refine ⟨?_,fun z nz => Classical.byContradiction (fun bad => nz (support ws os q d hd _ z bad)),by simp [guessSchedule],?_⟩
  · rw [attempt_sum_some] at ht ⊢
    linarith
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hj' := List.mem_range.mp hj
    refine ⟨by positivity,?_⟩
    have H := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ Fmax.log2+1 by omega)
    rw [pow_succ] at H
    have := Nat.log2_self_le hMax.ne'
    omega
end PESS.SmallSchedule
