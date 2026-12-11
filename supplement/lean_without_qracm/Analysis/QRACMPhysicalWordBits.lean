import Analysis.QRACMPhysicalCore

/-! Workspace of the reversible SSA compiler. Inputs, all three scratch
bits per declaration and the retained target bits are charged together. -/
namespace PESS.QRACMPhysicalBudget
open QRACMPrepared WordArithmeticProgram QuantumAlg FiniteAbelianPolynomial
open WindowCappedPivot WindowCappedTables SearchExecution PaperWindowTickets
open NumericSamplerResources PivotAccess QuantumSourceCircuit
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

variable {w a b : ℕ} [NeZero w]

def wordBits (p : Program w a b) (out : ℕ) :=
  a*w + 3*(compiled p).aig.decls.size + out

theorem word_bits_cost (p : Program w a b) (out : ℕ) :
    wordBits p out ≤ 12*(a*w+1+p.cost)+2*out := by
  have h := compiled_size p
  unfold wordBits
  omega

theorem word_bits (p : Program w a b) (out : ℕ) :
    wordBits p out ≤ 12*(a*w+1+43*(w+1)^2*p.steps)+2*out := by
  have h := p.cost_bound
  exact (word_bits_cost p out).trans (by omega)

theorem lowered_bits (w : ℕ) [NeZero w] (p : RawProgram.Program a b) (out : ℕ) :
    wordBits (RawWordNative.lowered w p).code out ≤
      12*(a*w+1+559*(w+1)^2*p.steps)+2*out := by
  have hs : (RawWordNative.lowered w p).code.steps ≤ 13 * p.steps :=
    RawWordLowering.lower_steps p (fun i => i)
  apply (word_bits _ _).trans
  have h := Nat.mul_le_mul_left (43*(w+1)^2) hs
  rw [←Nat.mul_assoc,show 43*(w+1)^2*13=559*(w+1)^2 by ring] at h
  omega

theorem trial_bits (n : ℕ) [NeZero n] :
    wordBits (firstTrialWord (w:=n) (trialRefs (copies n))).code n ≤ choose n := by
  apply (word_bits_cost _ _).trans
  rw [firstTrialWord_cost]
  simp only [trialRefs,List.length_ofFn,choose,le_refl]

theorem angle_bits (S : RawNumeric.Scalar) (p w : ℕ) [NeZero w] (beta : Bool) :
    wordBits (RawWordNative.lowered w (coefficientAngleBuild S p beta).code).code
      (QuantumAngleEncoding.width p) ≤
      12*(4*w+1+559*(w+1)^2*(2*p^2+32*p+55))+2*QuantumAngleEncoding.width p := by
  apply (lowered_bits _ _ _).trans
  gcongr
  exact coefficientAngleBuild_steps S p beta

theorem mux_bits (w q p : ℕ) [NeZero w] (l r : List ℕ) :
    wordBits (preparedFactorMux w q p l r) (4*w) ≤ 12*(w*7+1+473*(w+1)^2)+8*w := by
  have h := word_bits (preparedFactorMux w q p l r) (4*w)
  rw [show (preparedFactorMux w q p l r).steps = 11 by rfl] at h
  exact h.trans_eq (by ring)

end
end PESS.QRACMPhysicalBudget
