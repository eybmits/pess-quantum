import Analysis.FiniteAbelianCollisionRadix
import Analysis.FiniteAbelianCollisionFlag
import Analysis.FiniteAbelianComplexity
import PESS.NativeSearchReflection

/-! Uniform bounds for the padded search register, the reversible
decoder and the explicit-list equality circuit. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open FiniteAbelianPolynomial FiniteAbelianResourceSize FiniteAbelianCircuitWidths
open FiniteAbelianRadixPrograms QuantumPaddedExecution QuantumSourceCircuit SearchExecution
open FiniteAbelianSubmission FiniteAbelianCircuitSampler
local notation "L₀" => length q d
local notation "M₀" => (∏ i,d i)
local notation "D₀" => Digits d
variable [∀ i, NeZero (d i)]

def rowBits (L : ℕ) := 2*L+10

omit [∀ j, NeZero (q j)] in
theorem widths :
    m ≤ L₀ ∧ k ≤ L₀ ∧ (∑ i,d i) ≤ L₀ ∧ w d ≤ rowBits L₀ ∧
    width q d ≤ rowBits L₀ ∧ NativeSearchReflection.bits D₀ ≤ rowBits L₀ := by
  let L := L₀
  have H := sizes q d
  have hp := NeZero.pos (Q d)
  have dn : Q d ≤ 2^L := H.2
  have hr := (sourceDimension_bounds (Q d)).2
  have hr' : R d < 2^(L+1) := by rw [pow_succ]; change sourceDimension (Q d)<_; omega
  have hsize := Nat.size_le.mpr hr'
  have sq : (Q d).size ≤ L+1 := Nat.size_le.mpr (dn.trans_lt (by
    rw [pow_succ]
    have : 0 < 2^L := by positivity
    omega))
  have small : m ≤ L ∧ k ≤ L ∧ (∑ i,d i)+2 ≤ L := by unfold L length; omega
  have dim := NumericSamplerResources.indexBits_le _ _ hp dn
  have cap : scalarCap q d < 2^(L+1+L+1) := by
    rw [scalar_cap_eq,pow_succ,pow_add]
    have hm : m+1 ≤ 2^(L+1) := (Nat.succ_le_succ small.1).trans Nat.lt_two_pow_self.le
    have hu := Nat.mul_le_mul hm (show (∏ i,q i) ≤ 2^L from H.1)
    have ht := Nat.lt_two_pow_self (n:=L)
    have H' : 2^L ≤ 2^(L+1)*2^L := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have sc := Nat.size_le.mpr cap
  refine ⟨small.1,small.2.1,by omega,?_,?_,?_⟩
  · unfold w FiniteAbelianDigitProgram.rangeBits rowBits
    change (R d).size + (Q d).size + 2 + 1 ≤ 2*L+10
    omega
  · unfold width rowBits
    omega
  · rw [NativeSearchReflection.bits,digit_card]
    unfold rowBits
    change indexBits (Q d)+2 ≤ 2*L+10
    omega

def predNodes (L : ℕ) := L*rowBits L+1+559*(rowBits L+1)^2*(1+L*(9*L+10))

def flagBits (y : Group q) :=
  WordArithmeticQuantum.physicalBits (RawWordNative.lowered (width q d) (predicate q d a y).code).code 1

omit [∀ i, NeZero (d i)] [∀ j, NeZero (q j)] in
private theorem register_count (y : Group q) :
    let b := predicate q d a y
    flagBits q d a y ≤ m*width q d+3*(m*width q d+1+559*(width q d+1)^2*b.code.steps)+1 := by
  let b := predicate q d a y
  let p := (RawWordNative.lowered (width q d) b.code).code
  have g := WordArithmeticProgram.compiled_size p
  have hc := p.cost_bound
  have hl := RawWordLowering.lower_steps (w:=width q d) b.code (fun i => i)
  have hh := Nat.mul_le_mul_left (43*(width q d+1)^2) hl
  change 43*(width q d+1)^2*p.steps≤_ at hh
  change WordArithmeticQuantum.physicalBits p 1 ≤ m*width q d+3*(m*width q d+1+559*(width q d+1)^2*b.code.steps)+1
  unfold WordArithmeticQuantum.physicalBits
  nlinarith

omit [∀ j, NeZero (q j)] in
theorem flag_bounds (y : Group q) :
    (predicateCircuit q d a y).eventCost.card ≤ 12*predNodes L₀+2 ∧
    flagBits q d a y ≤ L₀*rowBits L₀+3*predNodes L₀+1 := by
  obtain ⟨mle,kle,dle,_,wid,_⟩ := widths q d
  have N : m*width q d+1+559*(width q d+1)^2*(predicate q d a y).code.steps ≤ predNodes L₀ := by
    rw [predicate_steps,List.sum_ofFn]
    unfold predNodes
    gcongr
  exact ⟨(predicate_gate_bound q d a y).trans (by gcongr),
    (register_count q d a y).trans (by gcongr)⟩

end
end PESS.FiniteAbelianCollision
