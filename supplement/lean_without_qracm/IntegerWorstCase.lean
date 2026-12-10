import IntegerHeadline
import Historical.IntegerWorstCaseRun
import Historical.IntegerTapeBudget
import Historical.IntegerInputWork
import Historical.IntegerRankControl
import Historical.IntegerQuantumRun
import Historical.IntegerRunResourcesSchedule
import Historical.IntegerFairMain
import Historical.IntegerPrimeRanks
import Historical.IntegerWordArena
import Historical.IntegerScalarWidths
import Historical.IntegerShortSchedule

/-! Public results for the integer experiment. The first two statements use
the idealized classical draws. The fair-bit experiment follows below. -/
namespace PESS.IntegerWorstCase
open IntegerStructure IntegerWorstCaseRun DenseBin DenseAlgorithmLaw

/-- Probability of returning an actual original-coordinate solution. The
event excludes failure and is about both returned subsets of this input. -/
theorem returns_collision {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (2:ℝ)/3 ≤ (run a hp).mass (fun o => ∃ z, o = some z ∧ Collision a z) := by
  classical
  obtain ⟨wins,sound⟩ := correct a hp
  apply wins.trans
  rw [DenseAlgorithmRejection.mass_eq_sum,Fintype.sum_option]
  simp only [reduceCtorEq,false_and,exists_const,ite_false,zero_add]
  unfold success
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Collision a z
  · simp [h]
  · simp [h,sound z h]

/-- Correctness and the complete dense-address allowance from the same
visible input parameters. Polynomial p is fixed independently of n and a. -/
theorem correctness_and_addresses :
    ∃ p : Polynomial ℕ, ∀ {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n),
      (2:ℝ)/3 ≤ (run a hp).mass (fun o => ∃ z, o = some z ∧ Collision a z) ∧
      (∀ z, ¬Collision a z → (run a hp).weight (some z)=0) ∧
      IntegerTapeBudget.scheduled a hp ≤ p.eval n * 2^IntegerHeadlineBudget.budgetBits n :=
  ⟨IntegerTapeBudget.polynomial, fun a hp =>
    ⟨returns_collision a hp,(correct a hp).2,IntegerTapeBudget.bounded a hp⟩⟩

/-- One operational execution, with the entire native quantum part charged on
each history. This projection leaves classical-control operations outside its
gate counter. The third conjunct counts raw addresses in dense trials. -/
theorem quantum_and_addresses {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let E := IntegerQuantumRun.run a hp
    (2:ℝ)/3 ≤ E.output.mass (fun o => ∃ z, o = some z ∧ Collision a z) ∧
    (∀ z, ¬Collision a z → E.output.weight (some z)=0) ∧
    IntegerTapeBudget.scheduled a hp ≤ IntegerTapeBudget.polynomial.eval n * 2^IntegerHeadlineBudget.budgetBits n ∧
    E.NativeBound ((IntegerQuantumRun.gatePolynomial.eval n * 2^IntegerHeadlineBudget.budgetBits n : ℕ):ℝ) ∧
    (∀ h, (E.usage h).activeBits ≤ IntegerQuantumRun.bitPolynomial.eval n ∧ (E.usage h).tableReads=0) := by
  obtain ⟨_,sound,native,space⟩ := IntegerQuantumRun.certified a hp
  exact ⟨(IntegerQuantumRun.output a hp) ▸ returns_collision a hp,sound,IntegerTapeBudget.bounded a hp,native,space⟩

/-- With only bounded fair tickets for ordinary random choices, success is
the event that both returned subsets are distinct and have equal sums on a. -/
theorem fair_returns_collision {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (2:ℝ)/3 ≤ (IntegerFairOriginal.run a hp).mass (fun o => ∃ z, o=some z ∧ Collision a z) := by
  classical
  obtain ⟨wins,sound⟩ := IntegerFairOriginal.correct a hp
  apply wins.trans
  rw [DenseAlgorithmRejection.mass_eq_sum,Fintype.sum_option]
  simp only [reduceCtorEq,false_and,exists_const,ite_false,zero_add]
  unfold success
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Collision a z
  · simp [h]
  · simp [h,sound z h]

theorem dyadic_envelope (n : ℕ) :
    (2:ℝ)^IntegerHeadlineBudget.budgetBits n ≤ 256 * (2:ℝ)^((281:ℝ)*n/1000) := by
  have hn : 1000 * IntegerHeadlineBudget.budgetBits n ≤ 281*n + 8000 := by
    have := IntegerHeadlineBudget.budgetBits_le_sharp n
    omega
  have hr : (1000:ℝ) * IntegerHeadlineBudget.budgetBits n ≤ 281*(n:ℝ) + 8000 := by
    exact_mod_cast hn
  calc
    (2:ℝ)^IntegerHeadlineBudget.budgetBits n
        = (2:ℝ)^((IntegerHeadlineBudget.budgetBits n:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ)^((281:ℝ)*n/1000 + 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 256 * (2:ℝ)^((281:ℝ)*n/1000) := by
      rw [Real.rpow_add (by norm_num)]
      norm_num
      <;> ring

/-- Main integer result in the counted hybrid model. Both resource bounds
hold on every history, including failed trials and unsuccessful keys. -/
theorem end_to_end {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    let E := IntegerFairMain.run a hp
    (2:ℝ)/3 ≤ E.output.mass (fun o => ∃ z, o=some z ∧ Collision a z) ∧
    (∀ z, ¬Collision a z → E.output.weight (some z)=0) ∧
    E.WorkBound (256 * ((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ) * (2:ℝ)^((281:ℝ)*n/1000)) ∧
    (∀ h, (E.usage h).activeBits≤IntegerQuantumRun.bitPolynomial.eval n ∧ (E.usage h).tableReads=0) ∧
    (∀ runs log, IntegerPhaseMemory.totalCells a hp runs log ≤
      IntegerPhaseMemory.fullStoragePolynomial.eval n * 2^IntegerHeadlineBudget.budgetBits n) := by
  obtain ⟨out,_,sound,work,quantum⟩ := IntegerFairMain.certified a hp
  refine ⟨?_,sound,?_,quantum,IntegerPhaseMemory.total_cells_bound a hp⟩
  · rw [out]; exact fair_returns_collision a hp
  · intro t
    apply (work t).trans
    push_cast
    exact (mul_le_mul_of_nonneg_left (dyadic_envelope n) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The same exponential time envelope allows initialization of the explicit
ordinary array for every admissible buffer layout. -/
theorem including_arena_init {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (h : (IntegerFairMain.run a hp).History) :
    ((IntegerFairMain.run a hp).usage h).work + (IntegerWordArena.allocate n).2 ≤
      IntegerFairMain.timePolynomial.eval n * 2^IntegerHeadlineBudget.budgetBits n +
        IntegerPhaseMemory.fullStoragePolynomial.eval n * 2^IntegerHeadlineBudget.budgetBits n := by
  have used := (IntegerFairMain.certified a hp).2.2.2.1 h
  rw [IntegerWordArena.allocate_writes]
  apply Nat.add_le_add_right
  exact_mod_cast used

end PESS.IntegerWorstCase
