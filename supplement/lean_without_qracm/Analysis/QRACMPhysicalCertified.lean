import Analysis.QRACMPhysicalProgramExecution
import Analysis.QRACMIntegerOriginalWork

/-! The two original-input solvers use the program from the blank
rank register on every call to the measured sampler. -/
namespace PESS.QRACMPhysicalBudget.FromBlank
open HybridExecution DenseAlgorithmLaw QRACMExecutionBudget FiniteAbelianPolynomial
open PaperModular QRACMSignedPrefixExecution IntegerStructure
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length)
local notation "m₀" => prefixLength q
local notation "prep" => (QRACMModularPrefix.prepare q a.get)
local notation "l₀" => (prep).1.1
local notation "r₀" => (prep).1.2

private theorem nonempty_prefix {u : ℕ} (h : q<2^u) : NeZero u := by
  constructor
  intro e
  rw [e,pow_zero] at h
  exact (not_lt_of_ge (NeZero.pos q)) h

def draw (B : ℕ) : Execution (Option (ZMod q)) :=
  let spec := halves q a hp
  let small := spec.2.2.2.1
  letI := nonempty_prefix q small
  runProgram l₀ r₀ q spec.2.2.2.2.2 small B spec.2.1

theorem draw_spec (B : ℕ) :
    (draw q a hp B).output = QRACMTotalAttempt.sampler l₀ r₀ q B ∧
    Fits (draw q a hp B)
      ((time routing m₀:ℝ)*(q:ℝ)^((11:ℝ)/40)) (space scratch m₀) := by
  obtain ⟨len,le,bal,small,shortest,red⟩ := halves q a hp
  let _ := nonempty_prefix q small
  have E := program_all_paths l₀ r₀ q red small B le shortest bal
  rw [len] at E
  exact ⟨program_output l₀ r₀ q red small B le,E⟩

def modular := solve q a hp (draw q a hp)

theorem signed_result :
    (2:ℝ)/3 ≤ success (modular q a hp).output ∧
    (∀xy,¬(xy.1≠xy.2 ∧ (∑i∈xy.1,(a.get i:ZMod q))=∑i∈xy.2,(a.get i:ZMod q)) →
      (modular q a hp).output.weight (some xy)=0) ∧
    Fits (modular q a hp)
      ((QRACMSignedPrefixWork.runtime (time routing) m₀:ℝ)*(q:ℝ)^((11:ℝ)/40))
      (QRACMSignedPrefixWork.qubits (space scratch) m₀) := by
  have G := signed_list q a hp (draw q a hp)
    (fun B _ => (draw_spec q a hp B).1)
  exact ⟨G.1,G.2,QRACMSignedPrefixWork.all_paths q a hp _ _ _
    (fun B _ => (draw_spec q a hp B).2)⟩

open QRACMIntegerOriginalWork
variable {n : ℕ} (v : Fin n → ℕ) (promise : total v + 1 < 2^n)

def nearDraw : Sampler v promise := fun hn near =>
  let p := QRACMNear.plan v promise hn near
  letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  draw p.key.q (QRACMNearExecution.signed p.weights)
    (by simpa [QRACMNearExecution.signed] using p.key.fits)

theorem near_contract :
    SamplerLaw v promise (nearDraw v promise) (time routing) (space scratch) := by
  intro hn near p q _ G _
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  exact draw_spec p.key.q (QRACMNearExecution.signed p.weights)
    (by simpa [QRACMNearExecution.signed] using p.key.fits) G

def integer := QRACMIntegerOriginalWork.run v promise (nearDraw v promise)

/-- The polynomial factors are chosen before the original input. -/
theorem integer_endpoint :
    ∃ T B : ℕ→ℕ, Bounded T ∧ Bounded B ∧
      ∀ {n : ℕ} (v : Fin n → ℕ) (promise : total v+1<2^n),
        (integer v promise).output = QRACMIntegerExecution.run v promise ∧
        (2:ℝ)/3 ≤ success (integer v promise).output ∧
        (∀ xy, ¬ QRACMFarRun.valid v xy →
          (integer v promise).output.weight (some xy)=0) ∧
        (integer v promise).Fits ((T n:ℝ)*Exponent n) (B n) := by
  obtain ⟨a,b⟩ := execution_poly route_poly.1 scratch_poly
  obtain ⟨T,B,ht,hb,H⟩ := QRACMIntegerOriginalWork.uniform a b
  exact ⟨T,B,ht,hb,fun v p => H v p _ (near_contract v p)⟩

private theorem enlarge {f : ℕ → ℕ} (h : Bounded f) :
    ∃ g, Bounded g ∧ ∀ m n, m ≤ n → f m ≤ g n := by
  obtain ⟨C,d,H⟩ := h
  refine ⟨fun n => C*(n+1)^d,⟨C,d,fun _ => le_rfl⟩,fun m n hmn => (H m).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hmn) d)

theorem signed_endpoint :
    ∃ T B : ℕ → ℕ, Bounded T ∧ Bounded B ∧
      ∀ (q : ℕ) [NeZero q] (a : List ℤ) (hp : q<2^a.length),
        (2:ℝ)/3 ≤ success (modular q a hp).output ∧
        (∀ xy, ¬(xy.1≠xy.2 ∧ (∑ i∈xy.1,(a.get i:ZMod q)) = ∑ i∈xy.2,(a.get i:ZMod q)) →
          (modular q a hp).output.weight (some xy)=0) ∧
        Fits (modular q a hp) ((T a.length:ℝ)*(q:ℝ)^((11:ℝ)/40)) (B a.length) := by
  obtain ⟨t,b⟩ := execution_poly route_poly.1 scratch_poly
  obtain ⟨t',b'⟩ := QRACMSignedPrefixWork.polynomials t b
  obtain ⟨T,ht,tmax⟩ := enlarge t'
  obtain ⟨B,hb,bmax⟩ := enlarge b'
  refine ⟨T,B,ht,hb,?_⟩
  intro q inst a hp
  have len := (prefix_bounds (NeZero.pos q) hp).1
  obtain ⟨prob,valid,fit⟩ := signed_result q a hp
  exact ⟨prob,valid,mono fit (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (tmax _ _ len)) (by positivity)) (bmax _ _ len)⟩


end
end PESS.QRACMPhysicalBudget.FromBlank
