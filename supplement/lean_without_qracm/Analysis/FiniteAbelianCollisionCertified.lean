import Analysis.FiniteAbelianCollisionLoop

/-! Corollary 2.3 on explicit input lists. All returned coordinates
index the original lists. Both bounding polynomials are independent
of the number of cyclic factors, the list family and the unknown surplus. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open FiniteAbelianPolynomial FiniteAbelianResourceSize
open HybridExecution DenseBin DenseAlgorithmLaw QuantumUniformSolver
local notation "V₀" => value d a
local notation "Q₀" => Fintype.card (Group q)
local notation "M₀" => (∏ i,d i)
local notation "L₀" => length q d

def setupLimit (L : ℕ) := L*(2*L+2)+L+3*L+(L+1)^2
def controllerBits (L : ℕ) := 8*(L+1)^2

/-- Prefix scan, group order, copied output indices and loop control. -/
def setup : Usage where
  classicalOps := (scan d Q₀ m).2 + k + 3*m + (L₀+1)^2
  activeBits := controllerBits L₀

theorem setup_work (hp : Q₀ < M₀) : (setup q d).work ≤ setupLimit L₀ := by
  have hm : m ≤ L₀ := by unfold length; omega
  have hk : k ≤ L₀ := by unfold length; omega
  simp only [Usage.work,setup,scan_result d _ (order_pos q) hp,Nat.add_zero,setupLimit]
  gcongr

def execute (hp : Q₀ < M₀) : Execution (Option (Digits d × Digits d)) :=
  let e := shrunk q d hp
  let src := restrictLists q d a e (shrink_spec q d hp).1
  let stages := loop q e src (guessSchedule (∏ i,e i))
  (stages.mapped (Option.map (liftPair q d hp))).prepend [] (setup q d)

theorem execute_output (hp : Q₀ < M₀) : (execute q d a hp).output = original q d a hp := by
  unfold execute
  dsimp only
  rw [Execution.prepend_output,Execution.mapped_output,loop_output]
  rfl

theorem controller_polynomials : Bounded runTime ∧ Bounded setupLimit ∧ Bounded controllerBits := by
  have h := one_poly.1
  let L := variable_bound
  refine ⟨?_,?_,?_⟩
  · exact bound_of% ((L+2)*(320*h))
  · exact bound_of% (L*(2*L+2)+L+3*L+(L+1)^2)
  · exact bound_of% (8*(L+1)^2)

theorem execute_limit (hp : Q₀ < M₀) (T S : ℕ → ℕ)
    (ht : ∀ i j, i ≤ j → runTime i ≤ T j) (hs : ∀ i j, i ≤ j → oneSpace i ≤ S j) :
    Limited (execute q d a hp)
      (((setupLimit L₀ + T L₀*(2*L₀+1):ℕ):ℝ)*Real.sqrt Q₀)
      (controllerBits L₀+S L₀) := by
  let e := shrunk q d hp
  let src := restrictLists q d a e (shrink_spec q d hp).1
  have len := shrink_length q d hp
  have h := loop_all q e src ((order_pos q).trans (shrink_spec q d hp).2.1.le)
  have one : (1:ℝ) ≤ Real.sqrt Q₀ := Real.one_le_sqrt.mpr (by exact_mod_cast order_pos q)
  refine ⟨?_,?_,?_⟩
  · intro i
    change (((setup q d).thenUse ((loop q e src (guessSchedule (∏ i,e i))).usage i)).work:ℝ) ≤ _
    rw [Usage.work_thenUse,Nat.cast_add]
    have F := (Nat.cast_le.mpr (setup_work q d hp) : ((setup q d).work:ℝ) ≤ setupLimit L₀)
    have G := (h.1 i).trans (mul_le_mul (Nat.cast_le.mpr (ht _ _ len))
      (sqrt_order q d hp) (by positivity) (by positivity))
    apply (add_le_add (F.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)) G).trans_eq
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  · intro i
    have H := h.2.1 i
    exact ⟨max_le (Nat.le_add_right _ _)
      ((H.1.trans (hs _ _ len)).trans (Nat.le_add_left _ _)),max_le le_rfl H.2⟩
  · intro i
    exact (Nat.zero_add _).trans (h.2.2 i)

/-- The measured execution returns two different original input tuples,
with a uniform worst-case resource bound and no coherent table access. -/
theorem collision_endpoint :
    ∃ T S : ℕ → ℕ, Bounded T ∧ Bounded S ∧
      ∀ {k m : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)] (d : Fin m → ℕ)
        (a : ∀ i, Fin (d i) → Group q) (hp : Fintype.card (Group q) < ∏ i,d i),
        let E := execute q d a hp
        (2:ℝ)/3 ≤ success E.output ∧
        (∀ z : Digits d × Digits d, ¬(z.1 ≠ z.2 ∧ value d a z.1 = value d a z.2) →
          E.output.weight (some z) = 0) ∧
        E.WorkBound ((T (length q d):ℝ)*Real.sqrt (Fintype.card (Group q))) ∧
        ∀ h, (E.usage h).activeBits ≤ S (length q d) ∧
          (E.usage h).retainedRecords = 0 ∧ (E.usage h).tableReads = 0 := by
  obtain ⟨r,c,b⟩ := controller_polynomials
  obtain ⟨T,bt,ht⟩ := envelope r
  obtain ⟨S,bs,hs⟩ := envelope one_poly.2
  refine ⟨fun n => setupLimit n + T n*(2*n+1),fun n => controllerBits n+S n,
    ?_,?_,?_⟩
  · exact bound_of% (c+bt*(2*variable_bound+1))
  · exact bound_of% (b+bs)
  intro k m q inst d a hp
  have H := execute_limit q d a hp T S ht hs
  have P := original_correct q d a hp
  dsimp only
  refine ⟨?_,?_,H.1,fun i => ⟨(H.2.1 i).1,Nat.eq_zero_of_le_zero (H.2.1 i).2,H.2.2 i⟩⟩
  · rw [execute_output]; exact P.1
  · rw [execute_output]; exact P.2

end
end PESS.FiniteAbelianCollision
