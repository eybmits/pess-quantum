import Schedule
import FilterArithmetic

/-!
Select each prime power by testing successive exponents from zero through
m. One multiplication updates the running power. The larger comparison
power is formed by repeated multiplication. The four primes are fixed
constants of the algorithm.
-/
namespace PESS.ClassicalBridge.Parameters.Setup
open ClassicalTree.Execution.Index.Filter
set_option maxHeartbeats 550000
set_option exponentiation.threshold 200000
variable {p r m : ℕ}

structure Result where
  data : ℕ
  tests : ℕ
  ticks : ℕ

/-- At each step v is the next power of p. Fuel includes the current test. -/
def seek (p target : ℕ) : ℕ → ℕ → Result
  | 0, v => ⟨v,0,0⟩
  | fuel+1, v =>
    let z := power v 100000
    if target ≤ z.data then ⟨v,1,z.ticks+1⟩
    else
      let q := seek p target fuel (v*p)
      ⟨q.data,q.tests+1,q.ticks+z.ticks+2⟩

def compute (p r m : ℕ) : Result :=
  let target := power 2 (r*m)
  let q := seek p target.data (m+1) 1
  ⟨q.data,q.tests,target.ticks+q.ticks+1⟩

theorem seek_spec (p target : ℕ) (h : ∃ k : ℕ, target ≤ (p^k)^100000)
    (fuel k : ℕ) (hk : k ≤ Nat.find h) (hf : Nat.find h < k+fuel) :
    (seek p target fuel (p^k)).data = p^Nat.find h ∧
    (seek p target fuel (p^k)).tests + k = Nat.find h + 1 := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    rw [seek]
    simp only [power_data]
    split
    · rename_i htest
      have he := le_antisymm hk (Nat.find_min' h htest)
      exact ⟨congrArg (fun b => p^b) he, by dsimp only; omega⟩
    · rename_i htest
      have hlt : k < Nat.find h := lt_of_le_of_ne hk (fun he =>
        htest (he.symm ▸ Nat.find_spec h))
      rw [← pow_succ]
      obtain ⟨hd,hs⟩ := ih (k+1) hlt (by omega)
      exact ⟨hd,by dsimp only; omega⟩

theorem seek_cost (p target fuel v : ℕ) :
    (seek p target fuel v).ticks ≤ 100002*fuel := by
  induction fuel generalizing v with
  | zero => simp [seek]
  | succ fuel ih =>
    rw [seek]
    simp only [power_ticks]
    have := ih (v*p)
    split <;> dsimp only <;> omega

theorem exponent_le (hp : p.Prime) (hr : r ≤ 19980) (m : ℕ) :
    Nat.find (threshold_exists hp r m) ≤ m := by
  apply Nat.find_min'
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show r*m ≤ m*100000 by rw [Nat.mul_comm r]; exact Nat.mul_le_mul_left m (by omega))).trans
      (Nat.pow_le_pow_left hp.two_le _)

theorem compute_spec (hp : p.Prime) (hr : r ≤ 19980) (m : ℕ) :
    (compute p r m).data = pick p hp r m ∧
    (compute p r m).tests = Nat.find (threshold_exists hp r m)+1 := by
  have he := exponent_le hp hr m
  have h := seek_spec p _ (threshold_exists hp r m) (m+1) 0 (Nat.zero_le _) (by omega)
  simpa only [compute, power_data, pick, pow_zero, Nat.add_zero] using h

theorem compute_tests (hp : p.Prime) (hr : r ≤ 19980) (m : ℕ) :
    (compute p r m).tests ≤ m+1 := by
  rw [(compute_spec hp hr m).2]
  exact Nat.succ_le_succ (exponent_le hp hr m)

theorem compute_ticks (p : ℕ) (hr : r ≤ 19980) (m : ℕ) :
    (compute p r m).ticks ≤ 120000*(m+1) := by
  simp only [compute,power_data,power_ticks]
  have := seek_cost p (2^(r*m)) (m+1) 1
  have := Nat.mul_le_mul_right m hr
  omega

/-- Bits sufficient for the integer comparisons, as a function of an
upper bound on the four primes and the input length. -/
def bits (C m : ℕ) := 100000*(C+1)*(m+1)

theorem power_le {C : ℕ} (hc : p ≤ C) {j : ℕ} (hj : j ≤ m) :
    p^j ≤ 2^(C*m) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (hc.trans Nat.lt_two_pow_self.le) _).trans
    (Nat.pow_le_pow_right (by positivity) hj)

theorem compared_bits {C : ℕ} (hc : p ≤ C) (hp : p.Prime) (hr : r ≤ 19980)
    (j : ℕ) (hj : j < (compute p r m).tests) :
    (power 2 (r*m)).peak ≤ 2^(bits C m) ∧
    (power (p^j) 100000).peak ≤ 2^(bits C m) := by
  have hm := compute_tests hp hr m
  constructor
  · apply (ClassicalTree.Execution.Index.Filter.power_bound 2 (r*m) (p := 1) le_rfl).trans
    apply Nat.pow_le_pow_right (by decide)
    unfold bits
    rw [one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply (ClassicalTree.Execution.Index.Filter.power_bound _ 100000 (power_le hc (show j ≤ m by omega))).trans
    apply Nat.pow_le_pow_right (by decide)
    unfold bits
    rw [Nat.mul_comm (C*m),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem compute_bits {C : ℕ} (hc : p ≤ C) (hp : p.Prime) (hr : r ≤ 19980) (m : ℕ) :
    (compute p r m).data ≤ 2^(C*m) := by
  rw [(compute_spec hp hr m).1]
  exact power_le hc (exponent_le hp hr m)

#print axioms seek_spec
#print axioms compute_spec
#print axioms compute_tests
#print axioms compute_ticks
#print axioms compared_bits
#print axioms compute_bits

end PESS.ClassicalBridge.Parameters.Setup
