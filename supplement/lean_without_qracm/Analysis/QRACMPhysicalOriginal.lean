import Analysis.QRACMPhysicalExecution
import Analysis.QRACMIntegerOriginalWork

/-! Composition on the original signed and integer inputs. The measured
sampler is fixed here. Only the layout resource allowances are parameters. -/
namespace PESS.QRACMPhysicalBudget
open HybridExecution DenseAlgorithmLaw QRACMExecutionBudget FiniteAbelianPolynomial
open PaperModular QRACMSignedPrefixExecution IntegerStructure
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable (routing scratch : ℕ → ℕ)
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
  let small := (halves q a hp).2.2.2.1
  letI := nonempty_prefix q small
  execute routing scratch l₀ r₀ q small B

theorem draw_spec (B : ℕ) :
    (draw routing scratch q a hp B).output = QRACMTotalAttempt.sampler l₀ r₀ q B ∧
    Fits (draw routing scratch q a hp B)
      ((time routing m₀:ℝ)*(q:ℝ)^((11:ℝ)/40)) (space scratch m₀) := by
  obtain ⟨len,le,bal,small,shortest,red⟩ := halves q a hp
  let _ := nonempty_prefix q small
  have E := all_paths routing scratch l₀ r₀ q red small B shortest le bal
  rw [len] at E
  exact ⟨output routing scratch l₀ r₀ q small B,E⟩

def modular := solve q a hp (draw routing scratch q a hp)

theorem signed_result :
    (2:ℝ)/3 ≤ success (modular routing scratch q a hp).output ∧
    (∀xy,¬(xy.1≠xy.2 ∧ (∑i∈xy.1,(a.get i:ZMod q))=∑i∈xy.2,(a.get i:ZMod q)) →
      (modular routing scratch q a hp).output.weight (some xy)=0) ∧
    Fits (modular routing scratch q a hp)
      ((QRACMSignedPrefixWork.runtime (time routing) m₀:ℝ)*(q:ℝ)^((11:ℝ)/40))
      (QRACMSignedPrefixWork.qubits (space scratch) m₀) := by
  have G := signed_list q a hp (draw routing scratch q a hp)
    (fun B _ => (draw_spec routing scratch q a hp B).1)
  exact ⟨G.1,G.2,QRACMSignedPrefixWork.all_paths q a hp _ _ _
    (fun B _ => (draw_spec routing scratch q a hp B).2)⟩

open QRACMIntegerOriginalWork
variable {n : ℕ} (v : Fin n → ℕ) (promise : total v + 1 < 2^n)

def nearDraw : Sampler v promise := fun hn near =>
  let p := QRACMNear.plan v promise hn near
  letI : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  draw routing scratch p.key.q (QRACMNearExecution.signed p.weights)
    (by simpa [QRACMNearExecution.signed] using p.key.fits)

theorem near_contract :
    SamplerLaw v promise (nearDraw routing scratch v promise) (time routing) (space scratch) := by
  intro hn near p q _ G _
  let _ : NeZero p.key.q := ⟨p.key.positive.ne'⟩
  exact draw_spec routing scratch p.key.q (QRACMNearExecution.signed p.weights)
    (by simpa [QRACMNearExecution.signed] using p.key.fits) G

def integer := QRACMIntegerOriginalWork.run v promise (nearDraw routing scratch v promise)

/-- The polynomial factors are chosen before the original input. -/
theorem integer_result (hr : Bounded routing) (hs : Bounded scratch) :
    ∃ T B : ℕ→ℕ, Bounded T ∧ Bounded B ∧
      ∀ {n : ℕ} (v : Fin n → ℕ) (promise : total v+1<2^n),
        (integer routing scratch v promise).output = QRACMIntegerExecution.run v promise ∧
        (2:ℝ)/3 ≤ success (integer routing scratch v promise).output ∧
        (∀ xy, ¬ QRACMFarRun.valid v xy →
          (integer routing scratch v promise).output.weight (some xy)=0) ∧
        (integer routing scratch v promise).Fits ((T n:ℝ)*Exponent n) (B n) := by
  obtain ⟨a,b⟩ := execution_poly hr hs
  obtain ⟨T,B,ht,hb,H⟩ := QRACMIntegerOriginalWork.uniform a b
  exact ⟨T,B,ht,hb,fun v p => H v p _ (near_contract routing scratch v p)⟩

end
end PESS.QRACMPhysicalBudget
