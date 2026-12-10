import Historical.IntegerSmallRun

/-! Stopping tests and bounds for the fixed modular subroutine of the
integer small-distance branch. Bounds use the original input length. -/
namespace PESS.IntegerSmallResources
open IntegerHeadlineBudget IntegerHeadlineThreshold IntegerHeadlineDense
open PivotAccess ConcreteDense PaddedDense PESSProof.Dictionary

/-- The low-excess arm's rejection predicate checks the pair actually returned
by its ordinary dictionary. The existential in the law can thus be tested
without searching over pairs of masks. -/
noncomputable def accepted (ws os : List ℕ) (q d : ℕ) [NeZero q]
    (h : SmallSchedule.History ws q d) : Bool :=
  match afterSample ws os d (SmallSchedule.w ws d) (SmallSchedule.P ws d)
      (SmallSchedule.pr ws d) h.2 h.1 with
  | none => false
  | some xy => decide (xy.1.1.length=ws.length ∧ xy.1.2.length=os.length ∧
      xy.2.1.length=ws.length ∧ xy.2.2.length=os.length ∧ xy.1≠xy.2 ∧
      residue q (fullKey ws os xy.1)=residue q (fullKey ws os xy.2))

theorem accepted_iff (ws os : List ℕ) (q d : ℕ) [NeZero q] (h : SmallSchedule.History ws q d) :
    accepted ws os q d h = true ↔ SmallSchedule.valid ws os q d h := by
  unfold accepted SmallSchedule.valid
  cases afterSample ws os d (SmallSchedule.w ws d) (SmallSchedule.P ws d)
      (SmallSchedule.pr ws d) h.2 h.1 <;> simp [validPair]

private theorem binary_sum (q s : ℕ) : (binaryWeights q s).sum + q = q*2^s := by
  induction s generalizing q with
  | zero => simp [binaryWeights]
  | succ s ih =>
    simp only [binaryWeights,List.sum_cons,pow_succ]
    have h := ih (2*q)
    nlinarith

private theorem original_sum (ws : List ℕ) (q : ℕ) (red : ∀ w∈ws,w<q) :
    ws.sum ≤ ws.length*q := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    have h := ih (fun w hw => red w (by simp [hw]))
    have ha := red a (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- Length and key bit length of the actual binary padded reduced prefix. -/
theorem padded_dimensions (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (hq : q < 2^ws.length) (red : ∀ w∈ws,w<q) :
    (padded ws q).length ≤ 2*n+1 ∧ (padded ws q).sum.size ≤ 2*n+3 := by
  have hs : ws.length.size ≤ ws.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have powlen : 2^ws.length ≤ 2^n := Nat.pow_le_pow_right (by decide) len
  have hl : ws.length ≤ 2^n := Nat.lt_two_pow_self.le.trans powlen
  have hq' : q ≤ 2^n := hq.le.trans powlen
  have hs' : 2^ws.length.size ≤ 2^n := Nat.pow_le_pow_right (by decide) (hs.trans len)
  have hsum := original_sum ws q red
  have hbin := binary_sum q ws.length.size
  have b₁ := Nat.mul_le_mul hl hq'
  have b₂ := Nat.mul_le_mul hq' hs'
  constructor
  · rw [padded_length]; omega
  · apply Nat.size_le.mpr
    rw [padded,List.sum_append,show 2*n+3=n+n+3 by omega,pow_add,pow_add]
    norm_num
    have p : 0 < 2^n := by positivity
    nlinarith

/-- Polynomial counting coefficient for both address tapes in every
repetition, before the common factor two to the budget exponent. -/
def drawPolynomial (n : ℕ) :=
  let m := 2*n+1
  let bits := 2*n+3
  (2*(2*(100*(1+hashLoss m bits)*(m+1)))) *
    (4*80*32000*(width m bits)^2*bucketCap m bits*(m+1)*(64*(2*n+1)^2)+1)

theorem padded_draws (n q : ℕ) (ws : List ℕ) (len : ws.length≤n)
    (hq : q < 2^ws.length) (red : ∀ w∈ws,w<q) :
    let z := padded ws q
    let h := block n z.length
    2*(2*inverseBound ws q h) * samples z.length z.sum.size (radiusCap h) h (threshold n z.length)
      ≤ drawPolynomial n * 2^budgetBits n := by
  dsimp only
  set z := padded ws q
  set m := 2*n+1
  set bits := 2*n+3
  let P := 4*80*32000*(width m bits)^2*bucketCap m bits*(m+1)*(64*(2*n+1)^2)
  obtain ⟨hl,hb⟩ := padded_dimensions n q ws len hq red
  change z.length ≤ m at hl
  change z.sum.size ≤ bits at hb
  have hh : block n z.length ≤ m := (min_le_left _ _).trans hl
  have inv : inverseBound ws q (block n z.length) ≤ 100*(1+hashLoss m bits)*(m+1) := by
    change 100*(1+hashLoss z.length z.sum.size)*(block n z.length+1) ≤ _
    unfold hashLoss
    gcongr
  have draw := draw_cap n z.length z.sum.size
  have cap : trialCap n z.length z.sum.size ≤ P*2^budgetBits n+1 := by
    unfold trialCap P bucketCap width
    gcongr
  have one : 1 ≤ 2^budgetBits n := Nat.one_le_pow _ _ (by decide)
  have dc := (draw.trans cap).trans (Nat.add_le_add_left one (P*2^budgetBits n))
  rw [←Nat.add_one_mul] at dc
  have both := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 inv)) dc
  simpa only [drawPolynomial,m,bits,P,Nat.mul_assoc] using both

open QuantumUniformSolver PESSProof.Historical.ModularCost

/-- Quantum work, maximum qubits and coherent table reads at every guess,
including incorrect guesses when the dense fallback provides success. -/
theorem quantum_caps {n m q : ℕ} [NeZero q] (a : Fin m → ZMod q)
    (len : m ≤ n) (hq : q<2^m) :
    let k := budgetBits n
    let B := 2^block n m
    (IntegerHeadlineSampler.samplerCap a B : ℝ) ≤ (2*k+2:ℕ) *
       (16384*(2:ℝ)^k * NativeSamplerCost.inputPolynomial (inputScale n)) ∧
    ∀ b∈guessSchedule B, ∀ pos : 0<b,
      let E := NativeSmallExecution.sample (fun _ : Fin m => 2) a b pos
      E.WorkBound (NativeSamplerCost.attemptCap (fun _ : Fin m => 2) a b : ℝ) ∧
      E.SpaceBound (NativeSamplerSpace.inputPolynomial (inputScale n)) 0 ∧
      ∀ h,(E.usage h).tableReads=0 := by
  dsimp only
  let k := budgetBits n
  have hh : block n m ≤ 2*k := min_le_right ..
  obtain ⟨work,each⟩ := IntegerHeadlineSampler.schedule_resources a hq (2^block n m) (by positivity)
    (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
  have iscale : inputScale m ≤ inputScale n := by unfold inputScale; omega
  constructor
  · rw [Nat.log2_two_pow] at work
    apply work.trans
    have hp : (2:ℝ)^(block n m) ≤ 2^(2*k) := pow_le_pow_right₀ (by norm_num) hh
    have hsq : Real.sqrt (2*((2^block n m : ℕ):ℝ)) ≤ 2*(2:ℝ)^k := by
      apply (Real.sqrt_le_iff).2
      rw [Nat.mul_comm 2 k,pow_mul] at hp
      push_cast
      exact ⟨by positivity,by nlinarith [sq_nonneg ((2:ℝ)^k)]⟩
    have pol : NativeSamplerCost.inputPolynomial (inputScale m) ≤ NativeSamplerCost.inputPolynomial (inputScale n) := by
      unfold NativeSamplerCost.inputPolynomial
      gcongr
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast Nat.add_le_add_right hh 2
    · apply mul_le_mul _ (by exact_mod_cast pol) (by positivity) (by positivity)
      linarith
  · intro b hb pos
    obtain ⟨hw,hs,hr⟩ := each b hb pos
    exact ⟨hw, (NativeSmallExecution.sample _ a b pos).space_mono hs
      (by unfold NativeSamplerSpace.inputPolynomial; gcongr) le_rfl,hr⟩

end PESS.IntegerSmallResources
