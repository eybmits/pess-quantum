module

public import PESS.TableWordPhase
public import PESS.SearchReindex
public import PESS.DenseAlgorithmTape
public import PESS.NativeSearchReflection

@[expose] public section

/-!
# Fixed-iteration search with an executed hybrid phase

The recursion calls its actual supplied phase implementation at every
iteration. Exact phase refinement transports its amplitudes, validated
Born weights, and complete failure/success law to the analyzed search.
The arithmetic implementations below supply this refinement using their
literal word programs; it is not a complexity hypothesis.
-/

namespace PESS.TableWordSearch

open scoped BigOperators
open QuantumAmplification SearchExecution SearchReindex
open DenseBin DenseAlgorithmLaw DenseAlgorithmTape

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- Native Hadamards prepare the actual search source, and every diffusion
uses the native Hadamard/zero-phase/Hadamard circuit. The supplied phase
implementation is actually invoked at each recursive step. -/
noncomputable def runWith
    (phase : State (SearchBasis X) → State (SearchBasis X)) : ℕ → State (SearchBasis X)
  | 0 => NativeSearchReflection.initial X
  | j + 1 => NativeSearchReflection.reflection X (phase (runWith phase j))

theorem runWith_eq (phase : State (SearchBasis X) → State (SearchBasis X))
    (mark : SearchBasis X → Bool)
    (hphase : ∀v, phase v = phaseFlip mark v) (j : ℕ) :
    runWith phase j = QuantumAmplification.run uniformSource mark j := by
  induction j with
  | zero => exact NativeSearchReflection.initial_correct X
  | succ j ih => simp only [runWith, NativeSearchReflection.reflection_correct,
      hphase, ih, QuantumAmplification.run, step]

noncomputable def outputWeight
    (phase : State (SearchBasis X) → State (SearchBasis X))
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool) (j : ℕ) (x : X) : ℝ :=
  if predicate x then Complex.normSq (runWith phase j (indexWith rank x, 0)) else 0

theorem outputWeight_eq
    (phase : State (SearchBasis X) → State (SearchBasis X))
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hphase : ∀v, phase v = phaseFlip (markWith rank predicate) v) (j : ℕ) (x : X) :
    outputWeight phase rank predicate j x = SearchTrace.outputWeightAt predicate j x := by
  simp only [outputWeight, runWith_eq phase _ hphase, SearchTrace.outputWeightAt, runWith_refines]

/-- This law uses the amplitudes of the actual supplied phase execution. -/
noncomputable def searchLaw
    (phase : State (SearchBasis X) → State (SearchBasis X))
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hphase : ∀v, phase v = phaseFlip (markWith rank predicate) v) (j : ℕ) :
    Law (Option X) where
  weight o := match o with
    | none => 1 - ∑ x, outputWeight phase rank predicate j x
    | some x => outputWeight phase rank predicate j x
  weight_nonneg o := by
    simp only [outputWeight_eq phase rank predicate hphase]
    exact (SearchTrace.searchLawAt predicate j).weight_nonneg o
  weight_sum := by rw [Fintype.sum_option]; ring

private theorem law_ext {A : Type*} [Fintype A] (p q : Law A) (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem searchLaw_eq
    (phase : State (SearchBasis X) → State (SearchBasis X))
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hphase : ∀v, phase v = phaseFlip (markWith rank predicate) v) (j : ℕ) :
    searchLaw phase rank predicate hphase j = SearchTrace.searchLawAt predicate j := by
  apply law_ext
  funext o
  cases o <;> simp only [searchLaw, SearchTrace.searchLawAt, outputWeight_eq phase rank predicate hphase]

theorem searchLaw_average
    (phase : State (SearchBasis X) → State (SearchBasis X))
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hphase : ∀v, phase v = phaseFlip (markWith rank predicate) v)
    (cap : ℕ) [NeZero cap] :
    bindLaw (PrimeHash.uniformLaw (Fin cap))
      (fun ticket => searchLaw phase rank predicate hphase ticket.val) =
        DenseAlgorithmLaw.searchLaw predicate cap := by
  simp_rw [searchLaw_eq]
  exact SearchTrace.searchLawAt_average predicate cap

section PlainProgram

open TableWordProgram TableWordQuantum TableWordPhase

variable {w n m : ℕ} [NeZero w] {J : Type*} [Fintype J]

theorem program_phase_correct
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : SearchBasis X → Frame w n 1 J) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0)
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hmark : ∀x, marker p selected e x = markWith rank predicate x)
    (v : State (SearchBasis X)) :
    logicalPhase p selected e v = phaseFlip (markWith rank predicate) v := by
  rw [logicalPhase_correct p selected e he hzero, funext hmark]

theorem tagged_program_phase_correct
    (p : Program w n m) (selected : Fin m × Fin w)
    (e : SearchBasis X → Frame w n 1 (Fin 4 × J)) (he : Function.Injective e)
    (hzero : ∀x, (e x).2.1 = 0)
    (rank : X ≃ Fin (Fintype.card X)) (predicate : X → Bool)
    (hmark : ∀x, (marker p selected e x && decide ((e x).2.2.1 = 0)) =
      markWith rank predicate x) (v : State (SearchBasis X)) :
    logicalTaggedPhase p selected e v = phaseFlip (markWith rank predicate) v := by
  rw [logicalTaggedPhase_correct p selected e he hzero, funext hmark]

end PlainProgram
end PESS.TableWordSearch
