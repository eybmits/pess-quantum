import Analysis.FiniteAbelianMeasurement
import PESS.QuantumNativeMeasurement
import PESS.NativeSamplerCost

/-! Native modular-addition and binary-QFT instructions act on one
coordinate with every other digit as a spectator. -/
namespace PESS.FiniteAbelianNativeMeasurement
open QuantumAmplification QuantumFourierMeasurement QuantumShiftCircuit QuantumNativeMeasurement
open FiniteAbelianCoefficients FiniteAbelianSampler
noncomputable section
open Classical
variable {k : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)]

def atDigit (b : ℕ) (i : Fin k) (y : ZMod (2^b)) (z : State (Group q)) (s : Group q) : ℂ :=
  let v (x : ZMod (q i)) := z (Function.update s i x)
  QuantumHadamard.runCircuit (executionCircuit (q:=q i) b) (initialTime b v) (s i,y)

theorem atDigit_correct (b : ℕ) (i : Fin k) (y : ZMod (2^b)) (z : State (Dual (Group q))) (s : Group q) :
    atDigit q b i y (fun s => z (character q s)) s = FiniteAbelianMeasurement.measureAt q i y z (character q s) := by
  unfold atDigit
  rw [executionCircuit_refines,phaseCircuit_executes]
  unfold phaseOutput timeState FiniteAbelianMeasurement.measureAt
  congr 1
  funext t
  rw [FiniteAbelianMeasurement.label_translation]
  have eq : Function.update s i (s i + (t.val : ZMod (q i))) =
      s + Pi.single i (t.val : ZMod (q i)) := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h,Pi.single_eq_of_ne h]
  simp only [eq]

def registers (b : ℕ) (y : Fin k → ZMod (2^b)) : List (Fin k) → State (Group q) → State (Group q)
  | [],z => z
  | i::is,z => atDigit q b i (y i) (registers b y is z)

theorem registers_correct (b : ℕ) (y : Fin k → ZMod (2^b)) (is : List (Fin k)) (z : State (Dual (Group q))) :
    registers q b y is (fun s => z (character q s)) =
      fun s => FiniteAbelianMeasurement.runRegisters q y is z (character q s) := by
  induction is generalizing z with
  | nil => rfl
  | cons i is ih =>
    simp only [registers,FiniteAbelianMeasurement.runRegisters]
    rw [ih]
    exact funext (atDigit_correct q b i (y i) _)

theorem register_mass (b : ℕ) (y : Fin k → ZMod (2^b)) (z : State (Dual (Group q))) :
    mass (registers q b y (List.finRange k) (fun s => z (character q s))) =
    mass (FiniteAbelianMeasurement.runRegisters q y (List.finRange k) z) := by
  rw [registers_correct]
  exact (labels q).sum_comp (fun χ => Complex.normSq (FiniteAbelianMeasurement.runRegisters q y (List.finRange k) z χ))

/-- These gates are counted on the same modular phase-estimation circuit
used at each coordinate of the recursive measurement. -/
def events (b : ℕ) (fits : ∀ i,q i≤2^b) :=
  ∑ i, NumericSamplerResources.phaseGateCount (q i) b (fits i)

theorem events_bound (b : ℕ) (fits : ∀ i,q i≤2^b) :
    events q b fits ≤ k * (6009*(b+1)^3) := by
  simpa [events] using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => NumericSamplerResources.phaseGateCount_bound (q i) b (fits i))

end
end PESS.FiniteAbelianNativeMeasurement
