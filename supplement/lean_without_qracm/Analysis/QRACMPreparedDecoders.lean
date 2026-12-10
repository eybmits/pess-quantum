import Analysis.QRACMPreparedExecution
import Historical.WindowCappedHalves

set_option maxRecDepth 3000

/-!
# Prepared-factor execution with coherent half decoders

These endpoints use the actual forward-search, copy and inverse-search
state from the two validated decoders. Costs here count guarded Grover
stages and applications of the source and its inverse.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification QuantumPreparation QuantumExcessExecution QuantumHadamard SearchExecution
open PaperWindowHalves PaperWindowRecovery PaperWindowSearchCircuit PaperWindowTickets
open PaperWindowValidated PaperWindowErasure
open DenseBin

noncomputable section

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

private theorem mass_separate {X Y : Type} [Fintype X] [Fintype Y]
    (v : State X) (w : State Y) : mass (separate v w) = mass v * mass w := by
  simp only [mass, separate, Fintype.sum_prod_type, Complex.normSq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]

private theorem mass_plane {X : Type} [Fintype X] (v : State X) (n : ℕ) :
    mass (plane v n) = mass v ^ n := by
  unfold mass
  simp only [plane, map_prod]
  calc
    _ = ∏ _ : Fin n, ∑ x : X, Complex.normSq (v x) :=
      (Fintype.prod_sum (fun (_ : Fin n) (x : X) => Complex.normSq (v x))).symm
    _ = _ := by simp

private theorem mass_withWord {X : Type} [Fintype X] {b : ℕ} (v : State X) (word : BitVec b) :
    mass (withWord v word) = mass v := by
  simp [mass, withWord, Fintype.sum_prod_type, apply_ite]

private theorem mass_input {X A : Type} [Fintype X] [Fintype A] [Nonempty A] {b : ℕ}
    (amp : State X) (word : X → BitVec b) (t : ℕ) :
    mass (input (A := A) amp word t) = mass amp := by
  have hi : mass (initial (A := A)) = 1 := by
    simp [initial, mass_separate, ket_mass]
  have hw (x : X) : mass (withWord (plane (initial (A := A)) t) (word x)) = 1 := by
    rw [mass_withWord, mass_plane, hi, one_pow]
  unfold mass at hw ⊢
  rw [Fintype.sum_prod_type]
  change (∑ x : X, ∑ w : (Fin t → TicketSpace A) × BitVec b,
    Complex.normSq (amp x * withWord (plane (initial (A := A)) t) (word x) w)) = _
  simp only [Complex.normSq_mul, ← Finset.mul_sum, hw, mul_one]

variable {q b : ℕ} [NeZero q]
variable {U V A : Type} [Fintype U] [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]

abbrev RecoveryWorkspace (A : Type) [Fintype A] (ell b : ℕ) :=
  (Fin (20 * (ell + 1)) → TicketSpace A) × BitVec b

def cleanWorkspace (A : Type) [Fintype A] [Nonempty A] (ell b : ℕ) :
    State (RecoveryWorkspace A ell b) :=
  withWord (plane (initial (A := A)) (20 * (ell + 1))) 0

theorem cleanWorkspace_mass (ell : ℕ) : mass (cleanWorkspace A ell b) = 1 := by
  have hi : mass (initial (A := A)) = 1 := by
    simp [initial, mass_separate, ket_mass]
  rw [cleanWorkspace, mass_withWord, mass_plane, hi, one_pow]

def recoveredFrequency (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b)
    (nr : V → BitVec b) (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V) (ell : ℕ) :
    State (Half q × RecoveryWorkspace A ell b) :=
  let t := 20 * (ell + 1)
  liftLeft halfFourier (recovery (validated a c nl nr rl rr) t
    (input (halfAmp a c) (original a c nl nr) t))

theorem recoveredFrequency_mass (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b)
    (nr : V → BitVec b) (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V) (ell : ℕ)
    (hl : Function.Injective a) (hr : Function.Injective c) :
    mass (recoveredFrequency a c nl nr rl rr ell) = 1 := by
  unfold recoveredFrequency
  rw [Unitary.mass_preserved, Unitary.mass_preserved, mass_input, halfAmp_mass _ _ hl hr]

/-- Joint residue law after coherent recovery, exact factor loading, and
amplification, with a round cap determined by the larger half. -/
def runSampler (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b)
    (nr : V → BitVec b) (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (ell : ℕ) (B : ℝ) (hl : Function.Injective a) (hr : Function.Injective c) : Law (Option (ZMod q)) :=
  sampleLaw (exactOutput a c B (recoveredFrequency a c nl nr rl rr ell))
    (preparedCap (Fintype.card V))
    ((complete_mass _ _ _ _).trans (recoveredFrequency_mass _ _ _ _ _ _ _ hl hr))
    (preparedCap_pos _)

theorem runSampler_success_from_error (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b)
    (nr : V → BitVec b) (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (ell : ℕ) (B : ℝ) (hl : Function.Injective a) (hr : Function.Injective c)
    (herr : mass (recoveredFrequency a c nl nr rl rr ell -
      idealInput a c (cleanWorkspace A ell b)) ≤ (1/64 : ℝ) ^ ell)
    (hell : 4 ≤ ell) (hsize : Fintype.card V ≤ 2 ^ ell)
    (hQ : q ≤ Fintype.card U * Fintype.card V) (hUV : Fintype.card U ≤ Fintype.card V)
    (hB : 0 < B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a c)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a c)) : ℝ)) :
    (1 : ℝ) / 10 ≤ ∑ r : ZMod q, if collision a c r then
      (runSampler a c nl nr rl rr ell B hl hr).weight (some r) else 0 := by
  change _ ≤ ∑ r : ZMod q, if collision a c r then
    residueWeight (exactOutput a c B (recoveredFrequency a c nl nr rl rr ell))
      (preparedCap (Fintype.card V)) r else 0
  rw [residueWeight_event]
  exact prepared_probability a c B (cleanWorkspace A ell b) (cleanWorkspace_mass ell) _
    (recoveredFrequency_mass a c nl nr rl rr ell hl hr) ell hell hsize
    herr hQ hUV hB hF hGuess

/-- The input cube is prepared by the verified coherent search decoder,
and the actual measured residue is a collision residue with probability
at least one tenth at a correct surplus guess. -/
theorem runSampler_success (a : U → ZMod q) (c : V → ZMod q) (nl : U → BitVec b)
    (nr : V → BitVec b) (rl : ZMod q → A → Option U) (rr : ZMod q → A → Option V)
    (ell : ℕ) (B : ℝ) (hl : Function.Injective a) (hr : Function.Injective c)
    (cl : Covered a rl) (cr : Covered c rr)
    (hell : 4 ≤ ell) (hsize : Fintype.card V ≤ 2 ^ ell)
    (hQ : q ≤ Fintype.card U * Fintype.card V) (hUV : Fintype.card U ≤ Fintype.card V)
    (hB : 0 < B) (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined a c)) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined a c)) : ℝ)) :
    (1 : ℝ) / 10 ≤ ∑ r : ZMod q, if collision a c r then
      (runSampler a c nl nr rl rr ell B hl hr).weight (some r) else 0 :=
  runSampler_success_from_error a c nl nr rl rr ell B hl hr
    (PaperWindowValidated.half_QFT a c nl nr hl hr rl rr cl cr ell) hell hsize hQ hUV hB hF hGuess

/-- Count all forward and inverse guarded search stages during the
amplified execution, before charging the cost of the address predicate. -/
theorem guarded_stages_total (ell K j : ℕ) (hK : 0 < K) (hj : j < preparedCap K) :
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) *
      ((2 * (20 * (ell + 1)) * searchCap A : ℕ) : ℝ) ≤
      8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt K * Real.sqrt (Fintype.card A) := by
  have H := mul_le_mul (counted_amplification_calls K j hK hj)
    (guarded_stages (A := A) (20 * (ell+1))) (by positivity) (by positivity)
  push_cast at H ⊢
  nlinarith only [H]

end
end PESS.QRACMPrepared
