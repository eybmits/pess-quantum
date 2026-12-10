import Analysis.ConcreteAllocatorRecordedModular
import Analysis.ConcreteAllocatorRecordedBounds

/-! Scale the recorded signed run's modeled work and ordinary workspace
at the original modulus exponent. -/
namespace PESS.ConcreteAllocatorTrackedWorkspace

open HybridExecution IntegerFairComposition IntegerStructure PaperModular
open IntegerWordArena IntegerHeadlineBudget IntegerPhaseMemory
open DenseBin DenseAlgorithmLaw Polynomial ModularWorkBudget

noncomputable section
open Classical
set_option maxHeartbeats 25000
set_option maxRecDepth 8000
attribute [local irreducible] capacity fullStoragePolynomial ModularWorstCase.timePolynomial

theorem recorded_modular_words_at_rate {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (h : (recordedModular q a hp).History) :
    (((recordedModular q a hp).usage h).retainedRecords:ℝ) ≤
      (71*(((1024*prefixPolynomial fullStoragePolynomial).eval (prefixLength q):ℕ):ℝ)+12)*
        (q:ℝ)^((9:ℝ)/25) := by
  let v := ambient (prefixLength q)
  have memory : (((recordedModular q a hp).usage h).retainedRecords:ℝ) ≤
      (preprocessingCells v+(70*capacity v+12):ℕ) := Nat.cast_le.mpr (recorded_modular_words q a hp h)
  have preparation : ((preprocessingCells v:ℕ):ℝ) ≤ capacity v := Nat.cast_le.mpr (preprocessing_le_capacity v)
  have backing : (capacity v:ℝ) ≤
      (((1024*prefixPolynomial fullStoragePolynomial).eval (prefixLength q):ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25) :=
    ConcreteAllocator.modular_capacity q (NeZero.pos q)
  have qOne : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have rate : (1:ℝ) ≤ (q:ℝ)^((9:ℝ)/25) := Real.one_le_rpow qOne (by positivity)
  push_cast at memory
  nlinarith only [memory, preparation, backing, rate]

theorem recorded_modular_work_at_rate {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    (recordedModular q a hp).WorkBound
      (((ModularWorstCase.timePolynomial.eval (prefixLength q):ℕ):ℝ)*(q:ℝ)^((9:ℝ)/25)) := by
  unfold recordedModular
  exact modular_outer_work q a hp _ _

theorem recorded_modular_coherent {n : ℕ} (q : ℕ) [NeZero q] (a : Fin n → ℤ) (hp : q<2^n) :
    ∀ history : (recordedModular q a hp).History,
      ((recordedModular q a hp).usage history).activeBits≤
        IntegerQuantumRun.bitPolynomial.eval (ambient (prefixLength q)) ∧
      ((recordedModular q a hp).usage history).tableReads=0 := by
  unfold recordedModular
  exact modular_outer_quantum q a hp _ _

end
end PESS.ConcreteAllocatorTrackedWorkspace
