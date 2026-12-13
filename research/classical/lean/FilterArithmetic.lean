import CountColumns

/-! Arithmetic execution for the empirical-entropy filter.

A product records one integer multiplication and the largest operand or
result in either subtree. Powers use repeated multiplication. These are
integer-operation counts with a separate width bound.
-/
namespace PESS.ClassicalTree.Execution.Index
open Finset
set_option maxHeartbeats 650000
set_option exponentiation.threshold 200000
variable {t u m n : ℕ}

namespace Filter

structure Number where
  data : ℕ
  ticks : ℕ
  peak : ℕ
  le_peak : data ≤ peak

def atom (a : ℕ) : Number := ⟨a,0,a,le_rfl⟩

def times (a b : Number) : Number :=
  ⟨a.data * b.data, a.ticks + b.ticks + 1,
    max (a.data*b.data) (max a.peak b.peak), le_max_left _ _⟩

theorem times_bound (a b : Number) {p q : ℕ} (ha : a.peak ≤ 2^p) (hb : b.peak ≤ 2^q) :
    (times a b).peak ≤ 2^(p+q) := by
  refine max_le ?_ (max_le ?_ ?_)
  · rw [pow_add]
    exact Nat.mul_le_mul (a.le_peak.trans ha) (b.le_peak.trans hb)
  · exact ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

def power (a : ℕ) : ℕ → Number
  | 0 => atom 1
  | n+1 => times (power a n) (atom a)

theorem power_data (a n : ℕ) : (power a n).data = a^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power,times,atom,ih,pow_succ]

theorem power_ticks (a n : ℕ) : (power a n).ticks = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power,times,atom,ih,Nat.add_zero]

theorem power_bound (a n : ℕ) {p : ℕ} (ha : a ≤ 2^p) :
    (power a n).peak ≤ 2^(p*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact le_rfl
  | succ n ih =>
    rw [power, Nat.mul_succ]
    exact times_bound _ _ ih ha

def step (x : Fin m → Counted Digits) (c : Counted Digits) (a : ℕ) :=
  let z := tally c.data x
  let p := power z.data a
  (⟨p.data,c.ticks + z.ticks + p.ticks,max z.data p.peak,
    p.le_peak.trans (le_max_right _ _)⟩ : Number)

def sweep (x : Fin m → Counted Digits) (a : ℕ) :
    {n : ℕ} → (Fin n → Counted Digits) → Number
  | 0, _ => atom 1
  | _+1, y => times (step x (y 0) a) (sweep x a (fun i => y i.succ))

theorem sweep_data (x : Fin m → Counted Digits) (a : ℕ) (y : Fin n → Counted Digits) :
    (sweep x a y).data = ∏ i, freq x (y i).data ^ a := by
  induction n with
  | zero => simp [sweep,atom]
  | succ n ih => simp only [sweep, times, step, power_data, tally_data, ih, Fin.prod_univ_succ]

theorem sweep_ticks (x : Fin m → Counted Digits) (a : ℕ) (y : Fin n → Counted Digits)
    (hx : small x) (hy : small y) : (sweep x a y).ticks ≤ (17+27*m+a)*n := by
  induction n with
  | zero => simp [sweep,atom]
  | succ n ih =>
    have h := ih (fun i => y i.succ) (fun i => hy i.succ)
    have h₀ := (hy 0).1
    have h₁ := tally_ticks (y 0).data x hx
    simp only [sweep, times, step, power_ticks, Nat.mul_succ]
    omega

theorem sweep_bound (x : Fin m → Counted Digits) (a : ℕ) (y : Fin n → Counted Digits)
    (ha : 1 ≤ a) : (sweep x a y).peak ≤ 2^(m*a*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact le_rfl
  | succ n ih =>
    have hz : (tally (y 0).data x).data ≤ 2^m :=
      (tally_le _ _).trans (Nat.lt_two_pow_self).le
    have hs : (step x (y 0) a).peak ≤ 2^(m*a) :=
      max_le (hz.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ ha))) (power_bound _ _ hz)
    rw [sweep,Nat.mul_succ, Nat.add_comm (m*a*n)]
    exact times_bound _ _ hs (ih _)

set_option pp.fullNames true
#print axioms power_data
#print axioms power_bound
#print axioms sweep_data
#print axioms sweep_ticks
#print axioms sweep_bound

end Filter
end PESS.ClassicalTree.Execution.Index
