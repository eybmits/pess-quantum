import Historical.SmallOriginal

/-! Native excess-sampling costs in the small-deficit branch of the ordinary-RAM
integer bound. The fixed schedule charges all 64 attempts at every scale,
including incorrect guesses. Classical dictionary and reduction costs are separate. -/
namespace PESS.IntegerHeadlineSampler

open PESSProof.Historical.ModularCost
open QuantumUniformSolver QuantumExcessExecution HybridExecution PivotAccess
open PaperSimpleSampler DenseBin DenseAlgorithmLaw ProbabilisticControl

variable {m q : ℕ} [NeZero q]

/-- The full native sampler budget for the 64-attempt arms of SmallSchedule.run. -/
noncomputable def samplerCap (a : Fin m → ZMod q) (bound : ℕ) : ℕ :=
  ((guessSchedule bound).map fun B =>
    64 * NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a B).sum

private theorem in_full_schedule {bound B : ℕ} (limited : bound ≤ 2^m)
    (hb : B ∈ guessSchedule bound) : B ∈ guessSchedule (2^m) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range.mpr ?_, rfl⟩
  have hi' := List.mem_range.mp hi
  have hm := CoreResourceExecution.log2_le_of_le_power bound m limited
  rw [Nat.log2_two_pow]
  omega

private theorem one_cap (a : Fin m → ZMod q) (hq : q < 2^m)
    (B : ℕ) (pos : 0 < B) (hb : B ∈ guessSchedule (2^m)) :
    (NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a B : ℝ) ≤
      128 * Real.sqrt B * NativeSamplerCost.inputPolynomial (inputScale m) := by
  let d := fun _ : Fin m => 2
  let K := NativeSamplerCost.inputPolynomial (inputScale m)
  have caps := local_cap d a (fun _ => by decide) (BinaryResourceBounds.binary_population m) hq.le B hb
  have hi : 1 ≤ naturalIterationCap B := Nat.one_le_pow _ _ (by decide)
  have prep := Nat.mul_le_mul_left (2*naturalIterationCap B) caps.1
  have fixed := Nat.mul_le_mul_left (naturalIterationCap B) caps.2.1
  have meas := Nat.mul_le_mul_right (NativeSamplerCost.measurementEvents (q:=q) (QuantumNumericSampler.precision B)) hi
  have hc : NativeSamplerCost.attemptCap d a B ≤ 4*naturalIterationCap B*K := by
    dsimp only [NativeSamplerCost.attemptCap,K]
    nlinarith only [prep, fixed, meas]
  calc
    _ ≤ ((4*naturalIterationCap B*K : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      push_cast
      have h := mul_le_mul_of_nonneg_right (naturalIterationCap_bound B pos) (Nat.cast_nonneg K)
      dsimp only [K] at h ⊢
      linarith

theorem schedule_resources (a : Fin m → ZMod q) (hq : q<2^m)
    (bound : ℕ) (pos : 0<bound) (limited : bound ≤ 2^m) :
    (samplerCap a bound : ℝ) ≤ (bound.log2+2 : ℕ) *
      (8192 * Real.sqrt (2*(bound:ℝ)) * NativeSamplerCost.inputPolynomial (inputScale m)) ∧
    ∀ B ∈ guessSchedule bound, ∀ hB : 0<B,
      let E := NativeSmallExecution.sample (fun _ : Fin m => 2) a B hB
      E.WorkBound (NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a B : ℝ) ∧
      E.SpaceBound (NativeSamplerSpace.inputPolynomial (inputScale m)) 0 ∧
      ∀ h, (E.usage h).tableReads=0 := by
  set L := guessSchedule bound
  let K := NativeSamplerCost.inputPolynomial (inputScale m)
  let W := 8192 * Real.sqrt (2*(bound:ℝ)) * K
  have point (B : ℕ) (hb : B ∈ L) :
      ((64 * NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a B : ℕ) : ℝ) ≤ W := by
    obtain ⟨posB, leB⟩ := ModularCompactSchedule.guessSchedule_member_bound bound B pos hb
    have cap := one_cap a hq B posB (in_full_schedule limited hb)
    have hs : Real.sqrt (B : ℝ) ≤ Real.sqrt (2 * (bound : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast leB)
    have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg K)
    dsimp only [W]; push_cast; dsimp only [K] at hs' ⊢; linarith
  constructor
  · have hl : L.length=bound.log2+2 := by simp [L,guessSchedule]
    calc
      _ = (L.map (fun B => ((64 * NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a B : ℕ) : ℝ))).sum := by
        simp [samplerCap, L, Nat.cast_list_sum, List.map_map, Function.comp_def]
      _ ≤ (L.map (fun _ => W)).sum := List.sum_le_sum point
      _ = _ := by simp [hl, W, K, nsmul_eq_mul]
  · intro B hb hB
    have cap := local_cap (fun _ : Fin m => 2) a (fun _ => by decide)
      (BinaryResourceBounds.binary_population m) hq.le B (in_full_schedule limited hb)
    exact ⟨NativeSmallExecution.sample_workBound _ _ _ hB,
      (NativeSmallExecution.sample _ a B hB).space_mono
        (NativeSmallExecution.sample_space _ a B hB) cap.2.2 le_rfl, fun _ => rfl⟩

/-- The same original-key branch that supplies valid witnesses also has a
square-root-in-the-threshold envelope for its entire quantum part. -/
theorem small_branch (ws os : List ℕ) (d k : ℕ) (hd : d ≤ ws.length)
    (hq : q < 2^(ws++os).length) (fits : 2*k ≤ (ws++os).length)
    (small : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ 2^(2*k)) :
    let B := 2^(2*k)
    let a := residueWeights (q:=q) (ws++os)
    (2:ℝ)/3 ≤ success (SmallOriginal.run ws os q d hd B) ∧
    (∀ tag, (SmallOriginal.run ws os q d hd B).weight (some tag) ≠ 0 →
      ∃ pair, SmallOriginal.result ws os q d tag = some pair ∧ validPair ws os (residue q) pair) ∧
    (samplerCap a B : ℝ) ≤ (2*k+2:ℕ) *
      (16384 * (2:ℝ)^k * NativeSamplerCost.inputPolynomial (inputScale (ws++os).length)) := by
  have law := SmallOriginal.small_deficit ws os q d hd (2^(2*k)) hq small
  refine ⟨law.1, law.2, ?_⟩
  have cap := (schedule_resources (residueWeights (q:=q) (ws++os)) hq (2^(2*k)) (by positivity)
    (Nat.pow_le_pow_right (by decide) fits)).1
  rw [Nat.log2_two_pow] at cap
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : Real.sqrt (2 * ((2^(2*k) : ℕ) : ℝ)) ≤ 2*(2:ℝ)^k := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · push_cast
      rw [Nat.mul_comm 2 k, pow_mul]
      nlinarith [sq_nonneg ((2:ℝ)^k)]
  linarith

/-- Use the whole prefix when it is shorter than the intended block. Its
population then bounds every possible excess, so the very same native
sampler handles the short-prefix fallback without a second quantum method. -/
theorem capped_branch (ws os : List ℕ) (d k : ℕ) (hd : d ≤ ws.length)
    (hq : q < 2^(ws++os).length)
    (eligible : (ws++os).length ≤ 2*k ∨
      binaryExcess (residueWeights (q:=q) (ws++os)) ≤ 2^(2*k)) :
    let m := (ws++os).length
    let B := 2^min m (2*k)
    let a := residueWeights (q:=q) (ws++os)
    (2:ℝ)/3 ≤ success (SmallOriginal.run ws os q d hd B) ∧
    (∀ tag, (SmallOriginal.run ws os q d hd B).weight (some tag) ≠ 0 →
      ∃ xy, SmallOriginal.result ws os q d tag = some xy ∧ validPair ws os (residue q) xy) ∧
    (samplerCap a B : ℝ) ≤ (2*k+2:ℕ) *
      (16384 * (2:ℝ)^k * NativeSamplerCost.inputPolynomial (inputScale m)) := by
  let m := (ws++os).length
  let a := residueWeights (q:=q) (ws++os)
  have pop : binaryExcess a ≤ 2^m := by
    have card : Fintype.card (∀ _ : Fin m, Fin 2) = 2^m := by simp
    have h := excess_le_population (ExcessFourier.boxSum (fun _ : Fin m => 2) a)
    rwa [card] at h
  by_cases short : m ≤ 2*k
  · dsimp only
    rw [min_eq_left short]
    have law := SmallOriginal.small_deficit ws os q d hd (2^m) hq pop
    refine ⟨law.1,law.2,?_⟩
    have cap := (schedule_resources a hq (2^m) (by positivity) le_rfl).1
    rw [Nat.log2_two_pow] at cap
    apply cap.trans
    have hpow : (2:ℝ)^m ≤ 2^(2*k) := pow_le_pow_right₀ (by norm_num) short
    have hs : Real.sqrt (2*((2^m : ℕ):ℝ)) ≤ 2*(2:ℝ)^k := by
      apply (Real.sqrt_le_iff).2
      rw [Nat.mul_comm 2 k,pow_mul] at hpow
      push_cast
      exact ⟨by positivity,by nlinarith [sq_nonneg ((2:ℝ)^k)]⟩
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast Nat.add_le_add_right short 2
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
  · dsimp only
    rw [min_eq_right (by omega : 2*k ≤ m)]
    exact small_branch ws os d k hd hq (by omega) (eligible.resolve_left short)

end PESS.IntegerHeadlineSampler
