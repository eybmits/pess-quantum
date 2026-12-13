import FilterArithmetic

/-!
The actual post-join filter. At heights one and two, test the empirical
entropy by integer powers. All other heights accept immediately. Each
entropy computation performs a quadratic number of integer operations
on numbers of quadratic bit length or less. This count includes collecting
the ordered columns each time they are compared.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 650000
set_option exponentiation.threshold 200000
variable {t u m n : ℕ}

namespace Filter

structure Report where
  result : Counted Bool
  peak : ℕ

def test (x : Fin m → Counted Digits) (num : ℕ) : Report :=
  let l := power m (100000*m)
  let r := times (power 2 (num*m)) (sweep x 100000 x)
  ⟨⟨decide (l.data ≤ r.data),l.ticks+r.ticks+3⟩,max l.peak r.peak⟩

theorem test_data (x : Fin m → Counted Digits) (num : ℕ) :
    (test x num).result.data = true ↔ entropy (fun i => (x i).data) num := by
  simp only [test, times, power_data, sweep_data, per_position, decide_eq_true_eq]
  exact Iff.rfl

theorem test_ticks (x : Fin m → Counted Digits) (num : ℕ) (hn : num ≤ 153929)
    (hx : small x) : (test x num).result.ticks ≤ 1000000 * (m+1)^2 := by
  have hs := sweep_ticks x 100000 x hx hx
  have hu := Nat.mul_le_mul_right m hn
  simp only [test, times, power_ticks]
  nlinarith

theorem test_peak (x : Fin m → Counted Digits) (num : ℕ) (hn : num ≤ 153929) :
    (test x num).peak ≤ 2^(300000 * (m+1)^2) := by
  have hl := power_bound m (100000*m) (p := m) Nat.lt_two_pow_self.le
  have hr := times_bound _ _ (power_bound 2 (num*m) (p := 1) le_rfl)
    (sweep_bound x 100000 x (by decide))
  have hu := Nat.mul_le_mul_right m hn
  refine max_le (hl.trans (Nat.pow_le_pow_right (by decide) ?_))
    (hr.trans (Nat.pow_le_pow_right (by decide) ?_)) <;> nlinarith

def perform (k : ℕ) (x : Block t u k) : Report :=
  if k = 1 then test (gather k x) 77131
  else if k = 2 then test (gather k x) 153929
  else ⟨⟨true,2⟩,0⟩

end Filter
open Filter

def checkPass (k : ℕ) (x : Block t u k) : Counted Bool := (perform k x).result

theorem checkPass_data (k : ℕ) (x : Block t u k) :
    (checkPass k x).data = true ↔ passes k x := by
  unfold checkPass perform passes
  by_cases h : k = 1
  · subst k
    simp only [ite_true, test_data, gather_data]
    simp
  by_cases g : k = 2
  · subst k
    simp only [ite_eq_right h, ite_true, test_data, gather_data]
    simp
  simp [h,g]

theorem checkPass_ticks (k : ℕ) (x : Block t u k) :
    (checkPass k x).ticks ≤ 1000000 * (t+u+1)^2 := by
  unfold checkPass perform
  split
  · exact test_ticks _ _ (by decide) (small_gather _ _ (by omega))
  split
  · exact test_ticks _ _ (by decide) (small_gather _ _ (by omega))
  change 2 ≤ 1000000 * (t+u+1)^2
  have : 0 < (t+u+1)^2 := by positivity
  omega

theorem checkPass_peak (k : ℕ) (x : Block t u k) :
    (perform k x).peak ≤ 2^(300000 * (t+u+1)^2) := by
  unfold perform
  split
  · exact test_peak _ _ (by decide)
  split
  · exact test_peak _ _ (by decide)
  exact Nat.zero_le _

set_option pp.fullNames true
#print axioms test_data
#print axioms test_peak
#print axioms test_ticks
#print axioms checkPass_data
#print axioms checkPass_ticks
#print axioms checkPass_peak
end PESS.ClassicalTree.Execution.Index
