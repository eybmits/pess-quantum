import Exponent
import Setup
import KeyWork

/-! A concrete deterministic function on the original list. The checker
counts a fixed prime as a program constant. Setup searches only exponents.
-/
namespace PESS.ClassicalBridge.Matrices.Search
open ClassicalMass ClassicalMass.Transfer ClassicalTree ClassicalTree.Execution
open ClassicalTree.Execution.Index Parameters Filter Topology
set_option maxHeartbeats 105000
set_option exponentiation.threshold 400

/-- All randomness in the theorem comes from the input. -/
def algorithm := solve (program Setup.params)

theorem implemented : refines (program Setup.params) :=
  refines_program Setup.params Setup.run_settings

theorem correct (n : ℕ) (a : Instance n) (p : Answer n) (h : algorithm n a.val = some p) :
    solution a.val p := solve_sound _ implemented n a p h

theorem high_probability :
    Tendsto (fun n => fraction (fun a : Instance n =>
      ∃ p, algorithm n a.val = some p ∧ solution a.val p)) atTop (𝓝 1) :=
  success_probability _ implemented

theorem failure :
    Tendsto (fun n => fraction (fun a : Instance n =>
      algorithm n a.val = none)) atTop (𝓝 0) := solve_limit _ implemented

noncomputable section

/-- A block allowance covers either an integer key, final predicate,
or output conversion. The entropy tests are charged by their own loops. -/
theorem local_cost (m : ℕ) (P : Input (left m) (right m)) :
    (∀ x, (Key.first P x).ticks + 2 ≤ blockWork m) ∧
    (∀ x, (Key.last P x).ticks + 2 ≤ blockWork m) ∧
    (∀ k ≤ 4, ∀ x, (Key.weight P k x).ticks + 2 ≤ blockWork m) ∧
    (∀ x : Record m, (Key.root 4 x).ticks ≤ blockWork m) ∧
    (∀ x : Record m, (Key.extract x).ticks ≤ blockWork m) ∧
    (∀ k, ∀ x : Block (left m) (right m) k, (checkPass k x).ticks ≤ blockWork m) := by
  have e : 1000000*(left m + right m + 1)^2 = blockWork m := by rw [lengths]; rfl
  exact ⟨fun x => (Key.first_ticks P x).trans_eq e,
    fun x => (Key.last_ticks P x).trans_eq e,
    fun k hk x => (Key.weight_ticks P k x hk).trans_eq e,
    fun x => (Key.root_ticks 4 x le_rfl).trans_eq e,
    fun x => Key.extract_ticks x,
    fun k x => (checkPass_ticks k x).trans_eq e⟩

/-- The extra two allowances cover input and digit preparation, then
the scan extracting the returned subsets. Small cases scan all pairs. -/
def overhead (m : ℕ) := (Setup.run m).ticks + 2 * blockWork m
def shortWork (n : ℕ) := ((pairs n).length+2) * blockWork n

def longTicks (n : ℕ) (a : Point n) : ℕ :=
  match n, a with
  | m+6, x => overhead m + treeWork x
  | _, _ => 0

def ticks (n : ℕ) (a : Point n) := if n < 16 then shortWork n else longTicks n a

def size (n : ℕ) := (n+1)^303 * factor n
def scale := (2^30+2)*1000000 + 3000000 + 1000001 * coefficient

theorem size_mono : Monotone size :=
  fun _ _ h => Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) _) (factor_mono h)

theorem quadratic (n : ℕ) : (n+1)^2 ≤ size n :=
  (Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 2 ≤ 303)).trans
    (Nat.le_mul_of_pos_right _ (factor_pos _))

theorem short_bound {n : ℕ} (hn : n < 16) :
    shortWork n ≤ (2^30+2)*1000000 * size n := by
  have he (x y z : ℕ) (hx : x ≤ 2^30) (hy : y ≤ z) :
      (x+2)*(1000000*y) ≤ (2^30+2)*1000000*z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_right hx _)) hy
  exact he _ _ _ (small_cost hn) (quadratic n)

private theorem setup_generic (m x : ℕ) (h : x ≤ 500000*(m+1)) :
    x + 2 * blockWork m ≤ 3000000 * size m := by
  have h1 : m+1 ≤ (m+1)^2 := by nlinarith
  apply le_trans _ (Nat.mul_le_mul_left 3000000 (quadratic m))
  unfold blockWork
  omega

theorem overhead_bound (m : ℕ) : overhead m ≤ 3000000 * size m :=
  setup_generic m _ (Setup.run_ticks m)

private theorem all_cases (A B C : ℕ)
    (smallcase : ∀ {n}, n < 16 → shortWork n ≤ A * size n)
    (init : ∀ m, overhead m ≤ B * size m)
    (large : ∀ m (a : Instance (m+6)), treeWork a.val ≤ C * size m)
    (n : ℕ) (a : Instance n) :
    ticks n a.val ≤ (A+B+C) * size n := by
  unfold ticks
  split
  · rename_i hn
    exact (smallcase hn).trans (Nat.mul_le_mul_right _ (by omega))
  · rename_i hn
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [add_comm] at he
    subst n
    rw [longTicks]
    apply (Nat.add_le_add (init m) (large m a)).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul (by omega) (size_mono (Nat.le_add_right m 6))

theorem large_time (m : ℕ) (a : Instance (m+6)) :
    treeWork a.val ≤ 1000001 * coefficient * size m :=
  (tree_bound a).trans_eq (Nat.mul_assoc (1000001 * coefficient) ((m+1)^303) (factor m))

theorem time_bound (n : ℕ) (a : Instance n) :
    ticks n a.val ≤ ((2^30+2)*1000000+3000000+1000001*coefficient) * size n :=
  @all_cases ((2^30+2)*1000000) 3000000 (1000001 * coefficient)
    (@short_bound) overhead_bound large_time n a

set_option pp.fullNames true
#print axioms implemented
#print axioms correct
#print axioms high_probability
#print axioms failure
#print axioms local_cost
#print axioms time_bound
end
end PESS.ClassicalBridge.Matrices.Search
