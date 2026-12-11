import Analysis.QRACMPhysicalSchedule

/-! The two original-input claims for the fixed, counted execution.
Both polynomial factors are chosen before the input and the modulus.
The accounting model is HybridExecution, including the per-ticket
charges for native words and measured outcomes in PhysicalSchedule. -/
namespace PESS.QRACMPhysicalBudget
open HybridExecution DenseAlgorithmLaw QRACMExecutionBudget FiniteAbelianPolynomial
open PaperModular IntegerStructure
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private theorem enlarge {f : ℕ → ℕ} (h : Bounded f) :
    ∃ g, Bounded g ∧ ∀ m n, m ≤ n → f m ≤ g n := by
  obtain ⟨C,d,H⟩ := h
  refine ⟨fun n => C*(n+1)^d,⟨C,d,fun _ => le_rfl⟩,fun m n hmn => (H m).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hmn) d)

def signedSolver (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length) :=
  modular routing scratch q a hp

def integerSolver {n : ℕ} (v : Fin n → ℕ) (hp : total v + 1 < 2^n) :=
  integer routing scratch v hp

theorem signed_endpoint :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length),
        (2:ℝ)/3 ≤ success (signedSolver q a hp).output ∧
        (∀ xy, ¬(xy.1≠xy.2 ∧ (∑ i∈xy.1,(a.get i:ZMod q)) = ∑ i∈xy.2,(a.get i:ZMod q)) →
          (signedSolver q a hp).output.weight (some xy)=0) ∧
        Fits (signedSolver q a hp) ((T a.length:ℝ)*(q:ℝ)^((11:ℝ)/40)) (B a.length) := by
  obtain ⟨t,b⟩ := execution_poly route_poly.1 scratch_poly
  obtain ⟨t',b'⟩ := QRACMSignedPrefixWork.polynomials t b
  obtain ⟨T,ht,tmax⟩ := enlarge t'
  obtain ⟨B,hb,bmax⟩ := enlarge b'
  refine ⟨T,B,ht,hb,?_⟩
  intro q inst a hp
  have len := (prefix_bounds (NeZero.pos q) hp).1
  obtain ⟨prob,valid,fit⟩ := signed_result routing scratch q a hp
  exact ⟨prob,valid,mono fit (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (tmax _ _ len)) (by positivity)) (bmax _ _ len)⟩

theorem integer_endpoint :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ {n : ℕ} (v : Fin n → ℕ) (hp : total v + 1 < 2^n),
        (integerSolver v hp).output = QRACMIntegerExecution.run v hp ∧
        (2:ℝ)/3 ≤ success (integerSolver v hp).output ∧
        (∀ xy, ¬ QRACMFarRun.valid v xy →
          (integerSolver v hp).output.weight (some xy)=0) ∧
        (integerSolver v hp).Fits ((T n:ℝ)*(2:ℝ)^(11*(n:ℝ)/50)) (B n) :=
  integer_result routing scratch route_poly.1 scratch_poly

end
end PESS.QRACMPhysicalBudget
