import Analysis.ConcreteAllocatorOriginal

/-! Budget one arena initialization and the actual same-history dictionary
workspace at the original input dimensions. -/
namespace PESS.ConcreteAllocatorExecution
open IntegerHeadlineBudget IntegerWordArena IntegerFairComposition DenseBin DenseAlgorithmLaw
open HybridExecution IntegerStructure IntegerWorstCaseRun ModularWorkBudget IntegerPhaseMemory
open IntegerHeadlineThreshold IntegerRunResources PaperModular Polynomial

noncomputable section
open Classical
set_option maxHeartbeats 120000
set_option maxRecDepth 4500
attribute [local irreducible] fullStoragePolynomial IntegerFairMain.timePolynomial ModularWorstCase.timePolynomial
  prefixPolynomial capacity preprocessingCells IntegerFairMain.run ModularWorstCase.run

/-- The allocated vector and the initialized preprocessing prefix each
receive one ordinary write per cell. -/
def setupOps (n : ℕ) := (ConcreteAllocatorDense.setupState n).writes

private theorem retained_le (n : ℕ) : preprocessingCells n ≤ capacity n := by
  rw [←ConcreteAllocatorDense.setup_live]
  exact (ConcreteAllocatorDense.setupState n).live_le_peak.trans (ConcreteAllocatorDense.setupState n).peak_le_capacity

theorem setupOps_bound (n : ℕ) : setupOps n ≤ 2*capacity n := by
  change (allocate n).2+preprocessingCells n ≤ 2*capacity n
  rw [allocate_writes]
  have retained := retained_le n
  omega

/-- The initialized arena and the ordinary dense dictionary workspace that
can coexist. The latter uses the actual retained rows, trie nodes, sort
cells, masks and address tapes of each reached terminal. -/
theorem dense_workspace (n : ℕ) (ws : List ℕ) (len : ws.length ≤ maxLen n) (bits : ws.sum.size ≤ maxLen n)
    (h : (IntegerDenseFairExecution.run n ws).History) :
    ∀ arm ∈ ConcreteAllocatorDense.arms n ws h,
      capacity n + (preprocessingCells n+ConcreteAllocatorDense.armCells arm) ≤ 2*capacity n := by
  intro arm _
  have room := ConcreteAllocatorDense.arm_room arm len bits (Nat.le_refl (preprocessingCells n))
  omega

/-- The initialized arena and ordinary low-branch workspace can coexist
for the actual reached label vector and measured residue. -/
theorem measured_workspace (n : ℕ) (ws os : List ℕ) (q : ℕ) [NeZero q]
    (fits : q < 2^(ws++os).length) (len : (ws++os).length ≤ n)
    (split : ws.length = min (ws.length+os.length) (2*budgetBits n))
    (small : (2^(ws.length+os.length))^2 < 256*2^n*(2^budgetBits n)^2) (red : ∀ x∈ws++os, x<q)
    (hd : radius ws.length≤ws.length) (B : ℕ)
    (h : (IntegerMeasuredFairExecution.lowExec ws os q hd B).History) :
    ∀ z ∈ ConcreteAllocatorMeasured.lowReads ws os q hd B h,
      capacity n + (preprocessingCells n+ConcreteAllocatorMeasured.frameCells ws os q z) ≤ 2*capacity n := by
  intro z _
  have room := ConcreteAllocatorMeasured.frame_room ws os (NeZero.pos q) fits len split small red z
    (Nat.le_refl (preprocessingCells n))
  omega

/-- Initialize the single arena once outside the original integer run. -/
def integerAllocated {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  (integer a hp).prepend [] {classicalOps := setupOps n}

/-- Allocate at the ambient dimension given by the modulus. -/
def modularAllocated {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :=
  (modular q a hp).prepend [] {classicalOps := setupOps (ambient (prefixLength q))}

private theorem prep_work {A : Type} [Fintype A] (E : Execution A) (charge : ℕ)
    (h : (E.prepend [] {classicalOps := charge}).History) :
    ((E.prepend [] {classicalOps := charge}).usage h).work = charge+(E.usage h).work := by
  change (({classicalOps := charge} : Usage).thenUse (E.usage h)).work = _
  rw [Usage.work_thenUse]
  rfl

private theorem charged_work {A : Type} [Fintype A] (E : Execution A) {cap extra : ℝ}
    (original : E.WorkBound cap) (charge : ℕ) (setup : (charge : ℝ) ≤ extra) :
    (E.prepend [] {classicalOps := charge}).WorkBound (cap+extra) := by
  intro h
  rw [prep_work, Nat.cast_add]
  exact (add_le_add setup (original h)).trans_eq (add_comm _ _)

theorem integer_output {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (integerAllocated a hp).output = (IntegerFairMain.run a hp).output := by
  rw [integerAllocated, Execution.prepend_output, integer_eq a hp false]

theorem modular_output {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    (modularAllocated q a hp).output = (ModularWorstCase.run q a hp).output := by
  rw [modularAllocated, Execution.prepend_output, modular_eq q a hp false]

/-- Charge the additional arena writes at the integer work exponent. -/
theorem integer_work {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (integerAllocated a hp).WorkBound
      ((256*((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ)+512*((fullStoragePolynomial.eval n:ℕ):ℝ))*
        2^((281:ℝ)*n/1000)) := by
  have setup : (setupOps n : ℝ) ≤ 512*((fullStoragePolynomial.eval n : ℕ):ℝ)*2^((281:ℝ)*n/1000) :=
    (Nat.cast_le.mpr (setupOps_bound n)).trans (by
      push_cast
      exact (mul_le_mul_of_nonneg_left (ConcreteAllocator.integer_capacity n) (by positivity)).trans_eq (by ring))
  rw [integerAllocated, integer_eq a hp false, add_mul]
  exact charged_work _ (IntegerWorstCase.end_to_end a hp).2.2.1 _ setup

/-- The extra charged arena writes keep the original modular exponent. -/
theorem modular_work {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let m := prefixLength q
    (modularAllocated q a hp).WorkBound ((((ModularWorstCase.timePolynomial.eval m:ℕ):ℝ)+
      2*(((1024*prefixPolynomial fullStoragePolynomial).eval m:ℕ):ℝ))*(q:ℝ)^((9:ℝ)/25)) := by
  let m := prefixLength q
  have setup : (setupOps (ambient m):ℝ) ≤
      2*(((1024*prefixPolynomial fullStoragePolynomial).eval m:ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25) :=
    (Nat.cast_le.mpr (setupOps_bound (ambient m))).trans (by
      push_cast
      exact (mul_le_mul_of_nonneg_left (ConcreteAllocator.modular_capacity q (NeZero.pos q)) (by positivity)).trans_eq (by
        simp only [m,PaperModular.prefixLength]
        ring))
  simp only [modularAllocated, modular_eq q a hp false, add_mul]
  exact charged_work _ (ModularWorstCase.end_to_end q a hp).2.2.1 _ setup

private theorem setupOps_covers_capacity (n : ℕ) : capacity n ≤ setupOps n := by
  change capacity n ≤ (allocate n).2+preprocessingCells n
  rw [allocate_writes]
  exact Nat.le_add_right ..

private theorem words_paid {A : Type} [Fintype A] (E : Execution A) (n : ℕ)
    (h : (E.prepend [] {classicalOps := setupOps n}).History) :
    capacity n ≤ ((E.prepend [] {classicalOps := setupOps n}).usage h).work := by
  rw [prep_work]
  exact (setupOps_covers_capacity n).trans (Nat.le_add_right ..)

/-- The allocated vector fits below the actual charged work on every original
integer execution history, including an immediate early result. -/
theorem integer_words_paid {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n)
    (h : (integerAllocated a hp).History) : capacity n ≤ ((integerAllocated a hp).usage h).work :=
  words_paid (integer a hp) n h

/-- The same paid storage bound holds for the actual signed modular histories. -/
theorem modular_words_paid {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (h : (modularAllocated q a hp).History) : capacity (ambient (prefixLength q)) ≤ ((modularAllocated q a hp).usage h).work :=
  words_paid (modular q a hp) (ambient (prefixLength q)) h

/-- Charging the arena affects only ordinary work. The native qubit and
coherent-access guarantees hold on the same integer histories. -/
theorem integer_quantum {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    ∀ h : (integerAllocated a hp).History,
      ((integerAllocated a hp).usage h).activeBits ≤ IntegerQuantumRun.bitPolynomial.eval n ∧
        ((integerAllocated a hp).usage h).tableReads = 0 := by
  rw [integerAllocated,integer_eq a hp false]
  intro h
  change max 0 ((IntegerFairMain.run a hp).usage h).activeBits ≤ _ ∧
    0+((IntegerFairMain.run a hp).usage h).tableReads=0
  simp only [zero_max,zero_add]
  exact (IntegerWorstCase.end_to_end a hp).2.2.2.1 h

/-- The signed modular arena charge leaves its native bounds unchanged on
all histories, including the ones terminated by a failed draw. -/
theorem modular_quantum {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    ∀ h : (modularAllocated q a hp).History,
      ((modularAllocated q a hp).usage h).activeBits ≤ ModularWorstCase.qubitPolynomial.eval (prefixLength q) ∧
        ((modularAllocated q a hp).usage h).tableReads = 0 := by
  rw [modularAllocated,modular_eq q a hp false]
  intro h
  change max 0 ((ModularWorstCase.run q a hp).usage h).activeBits ≤ _ ∧
    0+((ModularWorstCase.run q a hp).usage h).tableReads=0
  simp only [zero_max,zero_add]
  exact (ModularWorstCase.end_to_end q a hp).2.2.2 h

/-- Allocation contributes its exact write count on the particular history
whose original-index result is returned. -/
theorem integer_history {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    ∀ h : (integerAllocated a hp).History, ∃ original : (IntegerFairMain.run a hp).History,
      (integerAllocated a hp).flow.result h = (IntegerFairMain.run a hp).flow.result original ∧
      ((integerAllocated a hp).usage h).work = setupOps n+((IntegerFairMain.run a hp).usage original).work := by
  rw [integerAllocated,integer_eq a hp false]
  intro h
  exact ⟨h,rfl,prep_work _ _ h⟩

/-- The selected prefix, outcomes and stopping decisions in the signed
modular execution use the same history before and after the arena charge. -/
theorem modular_history {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    ∀ h : (modularAllocated q a hp).History, ∃ original : (ModularWorstCase.run q a hp).History,
      (modularAllocated q a hp).flow.result h = (ModularWorstCase.run q a hp).flow.result original ∧
      ((modularAllocated q a hp).usage h).work =
        setupOps (ambient (prefixLength q))+((ModularWorstCase.run q a hp).usage original).work := by
  rw [modularAllocated,modular_eq q a hp false]
  intro h
  exact ⟨h,rfl,prep_work _ _ h⟩

end
end PESS.ConcreteAllocatorExecution
