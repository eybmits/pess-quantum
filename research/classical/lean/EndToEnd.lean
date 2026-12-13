import Solver
import IndexedSpace
import SetupRange

/-!
# Theorem 4.4. Classical PESS on uniform ordered legal inputs

The object of the theorem is the deterministic list program in Solver.
The counters are for indexed records and integer arithmetic. Storage is
charged cumulatively, including failed branches. The final two clauses
give a common polynomial bit bound and the local operation bounds.
-/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival.SixSeed
open ClassicalTree ClassicalTree.Execution ClassicalTree.Execution.Index
open Parameters Filter Topology
noncomputable section
set_option maxHeartbeats 450000
set_option exponentiation.threshold 400

/-- All allocations in the lists and tries, plus one scratch cell per
arithmetic charge, suffice even if intermediate records are never freed. -/
def internalCells {m : ℕ} (a : Point (m+6)) :=
  allocations (instanceOf a) (keyBits m) (cap m) +
  calls (instanceOf a) (keyBits m) (cap m) (blockWork m)

def longCells (n : ℕ) (a : Point n) : ℕ :=
  match n, a with
  | m+6, x => overhead m + internalCells x
  | _, _ => 0

def cells (n : ℕ) (a : Point n) :=
  if n < 16 then shortWork n else longCells n a

theorem program_cost {m : ℕ} (a : Point (m+6)) :
    let P := inputFor (Setup.params m) a
    let r := widthFor p₃ m
    totalCost P r (cap m) (blockWork m) = treeWork a ∧
    allocations P r (cap m) + calls P r (cap m) (blockWork m) = internalCells a := by
  dsimp only
  rw [Setup.run_settings, inputFor_eq, widthFor_eq]
  exact ⟨rfl,rfl⟩

theorem storage (n : ℕ) (a : Point n) : cells n a ≤ 2 * ticks n a := by
  unfold cells ticks
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · rename_i hn
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [add_comm] at he
    subst n
    rw [longCells,longTicks,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide))
      (allocations_and_calls _ _ _ _)

theorem decoding {m : ℕ} (P : Params) (a : Point (m+6)) :
    (decodeRun P.a P.b P.c P.d (lastSix a)).ticks ≤ blockWork m :=
  (decodeRun_ticks _ _ _ _ _).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos m) _))

/-- The factor 2 in the exponent rounding and a second factor 2 for
allocation are absorbed into the same constant. -/
private theorem lift_bound (B : ℕ)
    (h : ∀ n (a : Instance n), ticks n a.val ≤ B * size n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (a : Instance n),
      (↑(max (ticks n a.val) (cells n a.val)) : ℝ) ≤
        C * ((n:ℝ)+1)^303 * (2:ℝ)^((0.1998:ℝ)*n) := by
  refine ⟨2 * (↑(2*(B+1):ℕ):ℝ),by positivity,?_⟩
  intro n a
  apply error_free_rate
  have hc : max (ticks n a.val) (cells n a.val) ≤ 2 * ticks n a.val :=
    max_le (Nat.le_mul_of_pos_left _ (by decide)) (storage _ _)
  apply hc.trans
  rw [Nat.mul_assoc, Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ ((h n a).trans (Nat.mul_le_mul_right _ (Nat.le_succ B)))

theorem resources :
    ∃ C : ℝ, 0 < C ∧ ∀ n (a : Instance n),
      (↑(max (ticks n a.val) (cells n a.val)) : ℝ) ≤
        C * ((n:ℝ)+1)^303 * (2:ℝ)^((0.1998:ℝ)*n) :=
  lift_bound _ time_bound

/-- All pairs are disjoint, distinct and have equal sums on the original
list. Only the success guarantee averages over ordered input lists. -/
theorem theorem_4_4 :
    (∀ n (a : Instance n) p, algorithm n a.val = some p →
      Disjoint p.1 p.2 ∧ p.1 ≠ p.2 ∧ ∑ i ∈ p.1, a.val i = ∑ i ∈ p.2, a.val i) ∧
    Tendsto (fun n => fraction (fun a : Instance n =>
      ∃ p, algorithm n a.val = some p ∧ solution a.val p)) atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n (a : Instance n),
      (↑(max (ticks n a.val) (cells n a.val)) : ℝ) ≤
        C * ((n:ℝ)+1)^303 * (2:ℝ)^((0.1998:ℝ)*n)) ∧
    (∀ m (a : Instance (m+6)), Setup.WidthCertificate a) ∧
    (∀ m (a : Instance (m+6)),
      let P := inputFor (Setup.params m) a.val
      let r := widthFor p₃ m
      totalCost P r (cap m) (blockWork m) = treeWork a.val ∧
      allocations P r (cap m) + calls P r (cap m) (blockWork m) = internalCells a.val) ∧
    (∀ m (a : Instance (m+6)), (Setup.run m).ticks ≤ 500000*(m+1) ∧
      (decodeRun (settings m).a (settings m).b (settings m).c (settings m).d
         (lastSix a.val)).ticks ≤ blockWork m ∧
      (∀ k ≤ 4, ∀ x, (Key.weight (instanceOf a.val) k x).ticks + 2 ≤ blockWork m) ∧
      (∀ x : Record m, (Key.root 4 x).ticks ≤ blockWork m) ∧
      (∀ x : Record m, (Key.extract x).ticks ≤ blockWork m) ∧
      (∀ k, ∀ x : Block (left m) (right m) k, (checkPass k x).ticks ≤ blockWork m)) :=
  ⟨correct, high_probability, resources, fun _ a => Setup.width_certificate a,
    fun _ a => program_cost a.val, fun m a => ⟨Setup.run_ticks m, decoding _ _, (local_cost m (instanceOf a.val)).2.2⟩⟩

set_option pp.fullNames true
#print axioms program_cost
#print axioms storage
#print axioms decoding
#print axioms resources
#print axioms theorem_4_4
end
end PESS.ClassicalBridge.Matrices.Search
