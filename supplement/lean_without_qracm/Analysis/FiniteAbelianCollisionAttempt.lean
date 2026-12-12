import Analysis.FiniteAbelianCollisionCost
import Analysis.FiniteAbelianCollisionSchedule
import PESS.HybridExecution

/-! A measured target followed by the two searches. The usage record
takes the maximum over the physical ticket choices within a measurement.
The second search may use any measured first witness. -/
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
open HybridExecution DenseBin DenseAlgorithmLaw ProbabilisticControl AlgorithmComposition QuantumUniformSolver
open QuantumAmplification SearchReindex
local notation "V₀" => value d a
local notation "Q₀" => Fintype.card (Group q)
local notation "T₀" => Option (Digits d × Digits d)

def measuredWeight (y : Group q) (ban : Option D₀) (x : D₀) :=
  let port := (indexWith (numbering d) x,(0:Fin 4))
  if test q d a y ban port then
    (∑ j ∈ Finset.range (searchCap D₀), Complex.normSq (gateIterations q d a y ban j port)) /
      searchCap D₀
  else 0

def pairMeasurement (y : Group q) : Law T₀ where
  weight o := match o with
    | none => (twoSearch (V₀) y).weight none
    | some z => measuredWeight q d a y none z.1 * measuredWeight q d a y (some z.1) z.2
  weight_nonneg o := by
    cases o with
    | none => exact (twoSearch (V₀) y).weight_nonneg _
    | some z =>
      simp only [measuredWeight,test_correct,gate_iterations]
      exact (measured_pair q d a y z.1 z.2) ▸ (twoSearch (V₀) y).weight_nonneg (some (z.1,z.2))
  weight_sum := by
    apply Eq.trans _ (twoSearch (V₀) y).weight_sum
    apply Finset.sum_congr rfl
    intro z _
    cases z with
    | none => rfl
    | some z =>
      simp only [measuredWeight,test_correct,gate_iterations]
      exact (measured_pair q d a y z.1 z.2).symm

private theorem same_law {A : Type} [Fintype A] {u v : Law A}
    (h : ∀ x, u.weight x = v.weight x) : u = v := by
  cases u
  cases v
  obtain rfl := funext h
  rfl

theorem pair_measurement (y : Group q) : pairMeasurement q d a y = twoSearch (V₀) y := by
  apply same_law
  intro o
  cases o with
  | none => rfl
  | some z =>
    simp only [pairMeasurement,measuredWeight,test_correct,gate_iterations]
    exact (measured_pair q d a y z.1 z.2).symm

def gates (B : ℕ) (y : Group q) :=
  (Finset.univ.sup fun j : Fin (2^drawBits B) => FiniteAbelianSubmission.events q d a B j.val) +
    2*(Finset.univ.sup fun p : Option D₀ × Fin (searchCap D₀) => searchCost q d a y p.1 p.2.val)

def wires (B : ℕ) (y : Group q) :=
  FiniteAbelianSubmission.qubits q d a B + Finset.univ.sup (searchBits q d a y) + overheadWord L₀

def charge (B : ℕ) (y : Group q) : Usage where
  classicalOps := overheadWord L₀
  nativeEvents := gates q d a B y
  activeBits := wires q d a B y

def one (B : ℕ) : Execution T₀ :=
  Execution.mixed (FiniteAbelianCircuitSampler.sampler q d a B) (fun y =>
    Execution.atom (pairMeasurement q d a y) [] (charge q d a B y))

theorem one_output (B : ℕ) : (one q d a B).output =
    onePass (V₀) (FiniteAbelianCircuitSampler.sampler q d a B) := by
  rw [one,Execution.mixed_output]
  simp only [Execution.atom_output,pair_measurement,onePass]

def oneTime (L : ℕ) := overheadWord L + (gatePolynomial L + 2*searchLimit L)
def oneSpace (L : ℕ) := qubitPolynomial L + spaceLimit L + overheadWord L

theorem one_poly : Bounded oneTime ∧ Bounded oneSpace := by
  have t : Bounded rowBits := by exact bound_of% (2*variable_bound+10)
  have o : Bounded overheadWord := by exact bound_of% (32*(variable_bound+1)*(t+1))
  obtain ⟨sg,sb⟩ := FiniteAbelianSubmission.polynomial_resources
  obtain ⟨g,b⟩ := search_polynomial
  constructor
  · exact bound_of% (o+(sg+2*g))
  · exact bound_of% (sb+b+o)

private theorem sup_le {X : Type} [Fintype X] (cost : X → ℕ) (t : ℝ) (ht : 0 ≤ t)
    (bound : ∀ x, (cost x:ℝ) ≤ t) : ((Finset.univ.sup cost:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Finset.sup_le fun x _ => Nat.le_floor (bound x))).trans (Nat.floor_le ht)

local notation "rt₀" => Real.sqrt (2*((M₀:ℕ):ℝ))

theorem one_bounds (B : ℕ) (hp : 0<M₀) (hb : B ∈ guessSchedule M₀) :
    (one q d a B).WorkBound ((oneTime L₀:ℝ)*rt₀) ∧
    (one q d a B).SpaceBound (oneSpace L₀) 0 ∧
    ∀ h, ((one q d a B).usage h).tableReads = 0 := by
  obtain ⟨lo,hi⟩ := scales _ _ hp hb
  have res := FiniteAbelianSubmission.resources q d a B lo hi
  have root : 1 ≤ rt₀ := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ 2*M₀ by omega))
  have sam := sup_le (fun j : Fin (2^drawBits B) => FiniteAbelianSubmission.events q d a B j.val)
    ((gatePolynomial L₀:ℝ)*rt₀) (by positivity)
    (fun j => (res j).1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hi)) (by positivity)))
  have S (y : Group q) := sup_le (fun p : Option D₀ × Fin (searchCap D₀) => searchCost q d a y p.1 p.2.val)
    ((searchLimit L₀:ℝ)*rt₀) (by positivity) (fun p =>
      (search_bounds q d a y p.1 p.2).1.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast (show M₀ ≤ 2*M₀ by omega))) (by positivity)))
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro h
    change ((charge q d a B h.1).work:ℝ) ≤ _
    simp only [charge,Usage.work,gates,Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) root)
      (add_le_add sam (mul_le_mul_of_nonneg_left (S h.1) (by norm_num : (0:ℝ)≤2)))).trans_eq
    simp only [oneTime,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · intro h
    refine ⟨?_,le_rfl⟩
    change wires q d a B h.1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add (res ⟨0,by positivity⟩).2
      (Finset.sup_le fun x _ => (search_bounds q d a h.1 x ⟨0,searchCap_pos⟩).2)) _

end
end PESS.FiniteAbelianCollision
