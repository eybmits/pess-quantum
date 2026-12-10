import Analysis.FiniteAbelianCircuitSampler
import Analysis.FiniteAbelianCircuitWidths
import Analysis.FiniteAbelianPolynomial

/-! Probability and resources for the same execution on the original input
lists, including the cost of unsuccessful guesses and every random branch. -/
namespace PESS.FiniteAbelianSubmission
open scoped BigOperators
open FiniteAbelianCoefficients FiniteAbelianResourceSize FiniteAbelianCircuitWidths FiniteAbelianPolynomial
open QuantumExcessExecution QuantumPreparation FiniteAbelianCircuitSampler
noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

/-- The fair ticket uses a native Hadamard word and one measurement per bit.
The two source flags are also measured. -/
def events (B j : ℕ) := FiniteAbelianSourceGates.cost q d a B j +
  ((NativeHadamard.circuit (drawBits B)).eventCost.card+drawBits B+2+radixEvents q+FiniteAbelianReadout.events q)

/-- Simultaneously reserving all the component registers also bounds reuse. -/
def qubits (B : ℕ) := drawBits B+sourceBits q d a (FiniteAbelianNumericSource.precision B) B+
  radixBits q+FiniteAbelianReadout.qubits q+2

def overhead (L : ℕ) := 2*common L + 2 + radixGateBound (common L) + FiniteAbelianReadout.gateBound (common L) (common L)
def gatePolynomial (L : ℕ) := 128*sourceGateBound L + overhead L
def qubitPolynomial (L : ℕ) := common L+sourceBitBound L+radixBitBound (common L)+FiniteAbelianReadout.bitBound (common L) (common L)+2

private theorem sum_bound {α : Type} (f : α → ℕ) (b : ℕ) (h : ∀ x,f x≤b) (l : List α) :
    (l.map f).sum≤l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h x) ih

private theorem readout_limits {k b T : ℕ} (hk : k≤T) (hb : b≤T) :
    FiniteAbelianReadout.gateBound k b≤FiniteAbelianReadout.gateBound T T ∧
    FiniteAbelianReadout.bitBound k b≤FiniteAbelianReadout.bitBound T T := by
  constructor
  · unfold FiniteAbelianReadout.gateBound; gcongr
  · unfold FiniteAbelianReadout.bitBound; gcongr

theorem resources (B : ℕ) (hB : 0<B) (hMax : B ≤ 2*∏ i,d i) (j : Fin (2^drawBits B)) :
    (events q d a B j.val : ℝ) ≤ gatePolynomial (length q d)*Real.sqrt B ∧
    qubits q d a B ≤ qubitPolynomial (length q d) := by
  let L := length q d
  let T := common L
  have W := limits q d B hMax
  have src := source_bounds q d a B hMax
  have rad := radix_bounds q T W.2.2.2.2 W.2.2.2.1
  have ro := FiniteAbelianReadout.costs q
  have readLimits := readout_limits W.2.2.2.2 W.2.1
  have rg := ro.1.trans readLimits.1
  have rq := ro.2.trans readLimits.2
  have db : drawBits B ≤ T := by
    refine le_trans ?_ W.2.2.1
    unfold drawBits FiniteAbelianNumericSource.precision QuantumNumericSampler.precision
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have cost := sum_bound _ _ src.1 (amplificationCode j.val)
  rw [amplificationCode_length] at cost
  have base : events q d a B j.val≤(4*j.val+1)*sourceGateBound L+overhead L := by
    apply Nat.add_le_add cost
    rw [NativeHadamard.circuit_events]
    have hb := Nat.mul_le_mul_left 2 db
    rw [←two_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hb 2) rad.1) rg
  have cap : 4*j.val+1 ≤ 4*naturalIterationCap B := by
    have hv : j.val<naturalIterationCap B := j.isLt
    omega
  have rc : ((4*j.val+1:ℕ):ℝ)≤128*Real.sqrt B := by
    have h : ((4*j.val+1:ℕ):ℝ)≤4*(naturalIterationCap B:ℝ) := by exact_mod_cast cap
    linarith only [h,naturalIterationCap_bound B hB]
  have hr : 1≤Real.sqrt (B:ℝ) := by
    have hb : (1:ℝ)≤B := by exact_mod_cast hB
    nlinarith only [hb,Real.sq_sqrt (Nat.cast_nonneg B),Real.sqrt_nonneg (B:ℝ)]
  constructor
  · have H : (events q d a B j.val : ℝ) ≤ ((4*j.val+1:ℕ):ℝ)*(sourceGateBound L:ℝ)+(overhead L:ℝ) := by exact_mod_cast base
    have A := mul_le_mul_of_nonneg_right rc (Nat.cast_nonneg (sourceGateBound L) (α:=ℝ))
    have O := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (overhead L) (α:=ℝ))
    change _≤(gatePolynomial L:ℝ)*Real.sqrt B
    unfold gatePolynomial; push_cast; nlinarith only [H,A,O]
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add db src.2) rad.2) rq) 2

/-- Joint probability and resource statement, with resource guarantees for all guesses. -/
theorem sampler (B : ℕ) (hB : 0<B) (hMax : B≤2*∏ i,d i) (hM : Fintype.card (Group q)≤∏ i,d i) :
    (∀ j : Fin (2^drawBits B), (events q d a B j.val:ℝ)≤gatePolynomial (length q d)*Real.sqrt B ∧
      qubits q d a B≤qubitPolynomial (length q d)) ∧
    (FiniteAbelianSampler.surplus d a≤B → B≤2*FiniteAbelianSampler.surplus d a →
      (1:ℝ)/10≤∑ x, if 2≤FiniteAbelianSampler.counts d a x then
        (FiniteAbelianCircuitSampler.sampler q d a B).weight x else 0) :=
  ⟨resources q d a B hB hMax,FiniteAbelianCircuitSampler.success q d a B hB hM⟩

end
end PESS.FiniteAbelianSubmission
