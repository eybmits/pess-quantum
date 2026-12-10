import Analysis.ConcreteAllocatorEndpoint

/-! Tie a charged ordinary memory profile to the same hybrid history as
its measured result. The ordinary surcharge cannot alter the finite
sample, witness, native gates, qubits or coherent-memory access. -/
namespace PESS.ConcreteAllocatorCharge
open HybridExecution IntegerWordArena ConcreteAllocator

noncomputable section

variable {A : Type} (E : Execution A)

/-- The extra ordinary charge and live word count are both indexed by the
original execution history. The caller supplies the executed word ledger. -/
def account (steps live : E.History → ℕ) : Execution A :=
  ⟨E.flow,fun h =>
    let use := E.usage h
    ⟨use.classicalOps+steps h,use.nativeEvents,use.tableReads,use.activeBits,use.retainedRecords+live h⟩⟩

@[simp] theorem account_output [Fintype A] [DecidableEq A] (steps live : E.History → ℕ) :
    (account E steps live).output = E.output := rfl

@[simp] theorem account_result (steps live : E.History → ℕ) (h : E.History) :
    (account E steps live).flow.result h = E.flow.result h := rfl

theorem account_work (steps live : E.History → ℕ) (h : E.History) :
    ((account E steps live).usage h).work = (E.usage h).work+steps h := by
  change (E.usage h).classicalOps+steps h+(E.usage h).nativeEvents+(E.usage h).tableReads = _
  unfold Usage.work
  omega

theorem account_words (steps live : E.History → ℕ) (h : E.History) :
    ((account E steps live).usage h).retainedRecords = (E.usage h).retainedRecords+live h := rfl

theorem account_quantum (steps live : E.History → ℕ) (h : E.History) :
    ((account E steps live).usage h).nativeEvents = (E.usage h).nativeEvents ∧
      ((account E steps live).usage h).activeBits = (E.usage h).activeBits ∧
      ((account E steps live).usage h).tableReads = (E.usage h).tableReads := by
  exact ⟨rfl,rfl,rfl⟩

/-- A fixed work multiplier pays a stage-by-stage ordinary surcharge after
kernel replacement. A separate constant pays the initial arena writes. -/
theorem account_bound (steps live : E.History → ℕ) (k setup : ℕ) {W : ℝ} (work : E.WorkBound W)
    (covered : ∀ h, steps h ≤ k*(E.usage h).work+setup) :
    (account E steps live).WorkBound ((k+1:ℝ)*W+setup) := by
  intro h
  rw [account_work E steps live h]
  have cost : ((E.usage h).work:ℝ)+(steps h:ℝ) ≤
      (k+1:ℝ)*((E.usage h).work:ℝ)+setup := by
    have bound : (steps h:ℝ) ≤ ((k*(E.usage h).work+setup:ℕ):ℝ) := Nat.cast_le.mpr (covered h)
    push_cast at bound
    nlinarith only [bound]
  rw [Nat.cast_add]
  exact cost.trans (add_le_add (mul_le_mul_of_nonneg_left (work h) (show 0≤(k:ℝ)+1 by positivity)) le_rfl)

/-- The measured operational bound and zero coherent-access guarantee are
kept together without expanding a large dependent history type. -/
def QuantumProfile (bits : ℕ) : Prop :=
  ∀ h, (E.usage h).activeBits≤bits ∧ (E.usage h).tableReads=0

theorem account_profile (bits : ℕ) (steps live : E.History → ℕ) (ok : QuantumProfile E bits) :
    QuantumProfile (account E steps live) bits := ok

/-- A newly initialized word pays one unit of the same ledger as the
classical work. A live buffer covered by this ledger is bounded by the
accounted run's work on that history. -/
theorem paid_words (steps live : E.History → ℕ) (covered : ∀ h,
    (E.usage h).retainedRecords+live h ≤ (E.usage h).work+steps h) (h : E.History) :
    ((account E steps live).usage h).retainedRecords ≤ ((account E steps live).usage h).work := by
  rw [account_words,account_work]
  exact covered h

end
end PESS.ConcreteAllocatorCharge

namespace PESS.ConcreteAllocatorExecution
open IntegerStructure PaperModular ModularWorkBudget IntegerWordArena IntegerPhaseMemory
open IntegerRunResources DenseBin DenseAlgorithmLaw HybridExecution ConcreteAllocatorCharge
open Polynomial
noncomputable section
open Classical
set_option maxHeartbeats 55000
set_option maxRecDepth 3500
attribute [local irreducible] capacity IntegerFairMain.run ModularWorstCase.run
  IntegerFairMain.timePolynomial ModularWorstCase.timePolynomial fullStoragePolynomial prefixPolynomial integer modular

/-- Conservative ordinary ledger for the packed workflow. Its first part
pays the one initialized allocation. The uniform second part accounts for
word-backed table movement and retained-record order handling. -/
def packedBudget {A : Type} [Fintype A] (n : ℕ) (E : Execution A) : Execution A :=
  account E (fun h => 32*(E.usage h).work+setupOps n) (fun _ => capacity n)

/-- This invokes the packed kernels on the original integer input and
carries their ordinary arena charge on that same execution. -/
def pricedInteger {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :=
  packedBudget n (integer a hp true)

/-- Signed modular inputs keep the modulus-only ambient arena dimension. -/
def pricedModular {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :=
  packedBudget (ambient (prefixLength q)) (modular q a hp true)

theorem pricedInteger_output {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (pricedInteger a hp).output = (IntegerFairMain.run a hp).output := by
  rw [pricedInteger,packedBudget,account_output,integer_eq a hp true]

theorem pricedModular_output {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    (pricedModular q a hp).output = (ModularWorstCase.run q a hp).output := by
  rw [pricedModular,packedBudget,account_output,modular_eq q a hp true]

private theorem packedBudget_work {A : Type} [Fintype A] (n : ℕ) (E : Execution A) {W : ℝ}
    (prior : E.WorkBound W) : (packedBudget n E).WorkBound (33*W+setupOps n) := by
  simpa only [packedBudget, Nat.cast_ofNat, show (32:ℝ)+1=33 by norm_num] using
    account_bound E _ (fun _ => capacity n) 32 (setupOps n) prior (fun _ => le_rfl)

/-- The extra ordinary charge changes a constant factor at the original
integer work exponent. The additive setup term has the same exponent by
`ConcreteAllocator.integer_capacity` and `setupOps_bound`. -/
theorem pricedInteger_work {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    (pricedInteger a hp).WorkBound
      (33*(256*((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ)*2^((281:ℝ)*n/1000))+setupOps n) := by
  have work : (integer a hp true).WorkBound
      (256*((IntegerFairMain.timePolynomial.eval n:ℕ):ℝ)*2^((281:ℝ)*n/1000)) := by
    rw [integer_eq a hp true]
    exact (IntegerWorstCase.end_to_end a hp).2.2.1
  exact packedBudget_work n (integer a hp true) work

/-- The additional setup term has the ordinary modular exponent and
modulus-only polynomial dependence, by `ConcreteAllocator.modular_capacity`. -/
theorem pricedModular_work {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    let m := prefixLength q
    (pricedModular q a hp).WorkBound
      (33*(((ModularWorstCase.timePolynomial.eval m:ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25))+setupOps (ambient m)) := by
  have work : (modular q a hp true).WorkBound
      (((ModularWorstCase.timePolynomial.eval (prefixLength q):ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25)) := by
    rw [modular_eq q a hp true]
    exact (ModularWorstCase.end_to_end q a hp).2.2.1
  exact packedBudget_work (ambient (prefixLength q)) (modular q a hp true) work

/-- The same charged execution has its original polynomial qubit bound
and zero coherent access. -/
theorem pricedInteger_profile {n : ℕ} (a : Fin n → ℕ) (hp : total a+1<2^n) :
    QuantumProfile (pricedInteger a hp) (IntegerQuantumRun.bitPolynomial.eval n) := by
  have prior : QuantumProfile (integer a hp true) (IntegerQuantumRun.bitPolynomial.eval n) := by
    rw [integer_eq a hp true]
    exact (IntegerWorstCase.end_to_end a hp).2.2.2.1
  exact account_profile _ _ _ _ prior

/-- The signed modular arena charge also preserves the original qubits and
zero coherent access after the actual prefix reduction. -/
theorem pricedModular_profile {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    QuantumProfile (pricedModular q a hp) (ModularWorstCase.qubitPolynomial.eval (prefixLength q)) := by
  have prior : QuantumProfile (modular q a hp true) (ModularWorstCase.qubitPolynomial.eval (prefixLength q)) := by
    rw [modular_eq q a hp true]
    exact (ModularWorstCase.end_to_end q a hp).2.2.2
  exact account_profile _ _ _ _ prior

/-- The physically initialized arena is counted on each charged history. -/
theorem packedBudget_words {A : Type} [Fintype A] (n : ℕ) (E : Execution A) (h : E.History) :
    ((packedBudget n E).usage h).retainedRecords = (E.usage h).retainedRecords+capacity n := rfl

/-- Each allocated ordinary arena word is paid by a preceding charged
initialization before the measured history begins. -/
theorem packedBudget_paid {A : Type} [Fintype A] (n : ℕ) (E : Execution A) (h : E.History) :
    capacity n ≤ ((packedBudget n E).usage h).work := by
  change capacity n ≤ ((account E (fun t => 32*(E.usage t).work+setupOps n) (fun _ => capacity n)).usage h).work
  rw [account_work E _ _ h]
  have cap : capacity n≤setupOps n := by
    change capacity n ≤ (allocate n).2+preprocessingCells n
    rw [allocate_writes]
    exact Nat.le_add_right ..
  omega

end
end PESS.ConcreteAllocatorExecution
