import Analysis.ConcreteAllocator
import Historical.ModularWorkBudget
import IntegerWorstCase

/-! Capacity of the same word arena at the input dimensions used by the
ordinary integer and modular solvers. Initialization uses one write per cell. -/
namespace PESS.ConcreteAllocator
open IntegerWordArena IntegerPhaseMemory Polynomial

attribute [local irreducible] fullStoragePolynomial

/-- The allocated capacity has the same exponential envelope as the
integer solver's work bound. -/
theorem integer_capacity (n : ℕ) :
    (capacity n : ℝ) ≤ 256*((fullStoragePolynomial.eval n : ℕ) : ℝ)*2^((281 : ℝ)*n/1000) := by
  rw [capacity, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ ((fullStoragePolynomial.eval n : ℕ) : ℝ) * (256 * (2 : ℝ)^((281 : ℝ)*n/1000)) :=
      mul_le_mul_of_nonneg_left (IntegerWorstCase.dyadic_envelope n) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The modular solver allocates at the ambient dimension of its reduced
prefix. The input-array length is absent from the auxiliary capacity bound. -/
theorem modular_capacity (q : ℕ) (hq : 0 < q) :
    (capacity (ModularWorkBudget.ambient (q.log2+1)) : ℝ) ≤
      (((1024*ModularWorkBudget.prefixPolynomial fullStoragePolynomial).eval (q.log2+1) : ℕ) : ℝ)*
        (q : ℝ)^((9 : ℝ)/25) :=
  ModularWorkBudget.scaled_work fullStoragePolynomial q hq

end PESS.ConcreteAllocator
