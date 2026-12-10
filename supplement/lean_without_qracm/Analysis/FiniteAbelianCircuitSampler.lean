import Analysis.FiniteAbelianSourceGates
import Analysis.FiniteAbelianRadixTransfer
import Analysis.FiniteAbelianReadout

/-! From the input lists to measured output values. A random iteration count
uses fair binary bits. The source, clean register transfer, cyclic-coordinate
phase measurements and binary decoding are those executed at that count. -/
namespace PESS.FiniteAbelianCircuitSampler
open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumPaddedExecution QuantumSourceCircuit QuantumExcessExecution
open FiniteAbelianCoefficients FiniteAbelianUniform FiniteAbelianRankedSource FiniteAbelianRadixPrograms
noncomputable section
set_option maxHeartbeats 1500000
variable {k m : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def flagged (B j : ℕ) (r : Fin (R q)) := FiniteAbelianSourceGates.state q d a B j ((r,true),true)

theorem padding (B j : ℕ) (r : Fin (R q)) (h : Q q≤r.val) : flagged q d a B j r=0 := by
  rw [flagged,FiniteAbelianSourceGates.state_correct,FiniteAbelianImplementation.state,FiniteAbelianRankedSource.amplified]
  simp [FiniteAbelianRankedSource.extend,FiniteAbelianRankedSource.read,order,not_lt_of_ge h]

def coordinates (B j : ℕ) (s : Group q) :=
  FiniteAbelianRadixTransfer.moved q (flagged q d a B j) (s,0,())

theorem coordinates_correct (B j : ℕ) : coordinates q d a B j=FiniteAbelianImplementation.slice q d a B j := by
  funext s
  rw [coordinates,FiniteAbelianRadixTransfer.moved_clean _ _ (padding q d a B j)]
  simp only [ite_true,flagged,FiniteAbelianSourceGates.state_correct]
  rfl

def drawBits (B : ℕ) := Nat.log2 (16*(Nat.sqrt B+1))
def measured (B j : ℕ) (x : Group q) := FiniteAbelianReadout.evaluate q (coordinates q d a B j) x

theorem measured_correct (B j : ℕ) (x : Group q) :
    measured q d a B j x=FiniteAbelianImplementation.measured q d a B j x := by
  rw [measured,coordinates_correct,FiniteAbelianReadout.evaluate_correct]

/-- Born weight of the measured native Hadamard register. -/
def ticketWeight (b : ℕ) (j : Fin (2^b)) :=
  Complex.normSq (NativePhaseGate.binaryApply (NativeHadamard.circuit b) (ket 0) j)

theorem ticket_uniform (b : ℕ) (j : Fin (2^b)) : ticketWeight b j = ((2^b : ℕ):ℝ)⁻¹ := by
  simp only [ticketWeight,NativeHadamard.prepares_uniform,Complex.normSq_inv,Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by positivity)]

def weight (B : ℕ) (x : Group q) :=
  ∑ j : Fin (2^drawBits B), measured q d a B j.val x * ticketWeight (drawBits B) j

theorem law_eq (B : ℕ) (x : Group q) :
    weight q d a B x = (FiniteAbelianImplementation.sampler q d a B).weight x := by
  change _ = FiniteAbelianImplementation.weight q d a B x
  simp only [weight,ticket_uniform,←div_eq_mul_inv,←Finset.sum_div,measured_correct,FiniteAbelianImplementation.weight,naturalIterationCap,drawBits]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => FiniteAbelianImplementation.measured q d a B j x) _

def sampler (B : ℕ) : DenseBin.Law (Group q) where
  weight := weight q d a B
  weight_nonneg x := law_eq q d a B x ▸ (FiniteAbelianImplementation.sampler q d a B).weight_nonneg x
  weight_sum := by simp_rw [law_eq]; exact (FiniteAbelianImplementation.sampler q d a B).weight_sum

theorem success (B : ℕ) (hB : 0<B) (hM : Fintype.card (Group q)≤∏ i,d i)
    (lo : FiniteAbelianSampler.surplus d a≤B) (hi : B≤2*FiniteAbelianSampler.surplus d a) :
    (1:ℝ)/10 ≤ ∑ x, if 2≤FiniteAbelianSampler.counts d a x then (sampler q d a B).weight x else 0 := by
  simp only [sampler,law_eq]
  exact FiniteAbelianImplementation.correct_guess q d a B hB hM lo hi

end
end PESS.FiniteAbelianCircuitSampler
