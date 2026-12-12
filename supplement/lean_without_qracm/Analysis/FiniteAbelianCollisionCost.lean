import Analysis.FiniteAbelianCollisionWidths
import Analysis.FiniteAbelianCollisionPhase

/-! Account for the native decoder, the two distinct control words,
copies, cleanup and repeated reflections on a single search history. -/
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
open WordArithmeticQuantum NativePhaseGate
variable (target : Group q) (ban : Option (Digits d))

def controlNodes (L : ℕ) := 3*rowBits L+1+43*(rowBits L+1)^2*11

omit [∀ j, NeZero (q j)] in
theorem control_bounds :
    (phaseCircuit d ban).eventCost.card ≤ 2*(12*controlNodes L₀+2)+1 ∧
    physicalBits (checkCode d ban) 1 ≤ 3*rowBits L₀+3*controlNodes L₀+1 := by
  have wid := (widths q d).2.2.2.1
  obtain ⟨ce,cb⟩ := kick_bound (checkCode d ban) (tap d)
  have S : (checkCode d ban).steps = 11 := rfl
  rw [S] at ce cb
  unfold phaseCircuit controlNodes
  exact ⟨ce.trans (by gcongr),cb.trans (by gcongr)⟩

def overheadWord (L : ℕ) := 32*(L+1)*(rowBits L+1)
def stepLimit (L : ℕ) := 2*(radixGateBound (rowBits L)+(12*predNodes L+2))+
  (2*(12*controlNodes L+2)+1)+(150*(rowBits L+1)+30)+overheadWord L
def spaceLimit (L : ℕ) := radixBitBound (rowBits L)+(L*rowBits L+3*predNodes L+1)+
  (3*rowBits L+3*controlNodes L+1)+(16*(rowBits L+1)+4)+overheadWord L
def searchLimit (L : ℕ) := 2*rowBits L + 33*stepLimit L

def roundCost :=
  2*(radixEvents d+(predicateCircuit q d a target).eventCost.card)+
  (phaseCircuit d ban).eventCost.card+NativeSearchReflection.reflectionEvents D₀+overheadWord L₀
def searchBits :=
  radixBits d+flagBits q d a target+physicalBits (checkCode d ban) 1+
    NativeSearchReflection.activeBits D₀+overheadWord L₀
def searchCost (j : ℕ) := 2*NativeSearchReflection.bits D₀+(j+1)*roundCost q d a target ban

theorem search_polynomial : Bounded searchLimit ∧ Bounded spaceLimit := by
  let L := variable_bound
  have t : Bounded rowBits := by exact bound_of% (2*L+10)
  have n : Bounded (fun s => nodes (rowBits s)) := by exact bound_of% ((t+1)*t+1+559*(t+1)^2*(3*t+5))
  have p : Bounded predNodes := by exact bound_of% (L*t+1+559*(t+1)^2*(1+L*(9*L+10)))
  have c : Bounded controlNodes := by exact bound_of% (3*t+1+43*(t+1)^2*11)
  have o : Bounded overheadWord := by exact bound_of% (32*(L+1)*(t+1))
  have g : Bounded (fun s => radixGateBound (rowBits s)) := by exact bound_of% ((t+1)*(12*n+2*t))
  have b : Bounded (fun s => radixBitBound (rowBits s)) := by exact bound_of% ((t+1)*((t+1)*t+3*n+t)+(t+1)*t)
  have step : Bounded stepLimit := by exact bound_of% (2*(g+(12*p+2))+(2*(12*c+2)+1)+(150*(t+1)+30)+o)
  constructor
  · exact bound_of% (2*t+33*step)
  · exact bound_of% (b+(L*t+3*p+1)+(3*t+3*c+1)+(16*(t+1)+4)+o)

theorem search_bounds (j : Fin (searchCap D₀)) :
    (searchCost q d a target ban j.val:ℝ) ≤ searchLimit L₀*Real.sqrt ((M₀:ℕ):ℝ) ∧
    searchBits q d a target ban ≤ spaceLimit L₀ := by
  obtain ⟨le,_,_,nw,_,sw⟩ := widths q d
  have w' : m ≤ rowBits L₀ := le.trans (by unfold rowBits; omega)
  obtain ⟨rg,rb⟩ := radix_bounds d _ w' nw
  obtain ⟨fg,fb⟩ := flag_bounds q d a target
  obtain ⟨cg,cb⟩ := control_bounds q d ban
  have sg := (NativeSearchReflection.reflectionEvents_bound D₀).trans
    (show _ ≤ 150*(rowBits L₀+1)+30 by gcongr)
  have sb := (NativeSearchReflection.activeBits_bound D₀).trans
    (show _ ≤ 16*(rowBits L₀+1)+4 by gcongr)
  have per : roundCost q d a target ban ≤ stepLimit L₀ := by
    unfold roundCost stepLimit
    gcongr
  refine ⟨?_,by unfold searchBits spaceLimit; gcongr⟩
  have one : (1:ℝ) ≤ Real.sqrt ((M₀:ℕ):ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (NeZero.pos (Q d)))
  have count : ((j.val+1:ℕ):ℝ) ≤ 33*Real.sqrt ((M₀:ℕ):ℝ) := by
    have H := search_cap_bound (X:=D₀)
    rw [digit_card] at H
    exact (Nat.cast_le.mpr j.isLt).trans (H.trans (by linarith))
  rw [searchCost,Nat.cast_add,Nat.cast_mul (j.val+1)]
  have prep := (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 sw) :
    ((2*NativeSearchReflection.bits D₀:ℕ):ℝ) ≤ (2*rowBits L₀:ℕ))
  apply (add_le_add (prep.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one))
    (mul_le_mul count (Nat.cast_le.mpr per) (by positivity) (by positivity))).trans_eq
  unfold searchLimit
  push_cast
  ring

end
end PESS.FiniteAbelianCollision
