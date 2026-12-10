import Mathlib.Algebra.Order.Ring.Nat

/-! A polynomial bound on natural-valued resource counts in the input length. -/
namespace PESS.FiniteAbelianPolynomial

def Bounded (f : ℕ → ℕ) := ∃ C d : ℕ, ∀ n, f n≤C*(n+1)^d

theorem constant (c : ℕ) : Bounded (fun _ => c) := ⟨c,0,by simp⟩
theorem variable_bound : Bounded (fun n => n) := ⟨1,1,by simp⟩

theorem add {f g : ℕ → ℕ} (a : Bounded f) (b : Bounded g) : Bounded (fun n => f n+g n) := by
  obtain ⟨A,u,hu⟩ := a
  obtain ⟨B,v,hv⟩ := b
  refine ⟨A+B,u+v,fun n => ?_⟩
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hu n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (hv n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem multiply {f g : ℕ → ℕ} (a : Bounded f) (b : Bounded g) : Bounded (fun n => f n*g n) := by
  obtain ⟨A,u,hu⟩ := a
  obtain ⟨B,v,hv⟩ := b
  refine ⟨A*B,u+v,fun n => ?_⟩
  simpa only [pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul (hu n) (hv n)

theorem power {f : ℕ → ℕ} (a : Bounded f) (e : ℕ) : Bounded (fun n => (f n)^e) := by
  obtain ⟨C,d,h⟩ := a
  refine ⟨C^e,d*e,fun n => ?_⟩
  simpa only [Nat.mul_pow,←pow_mul] using Nat.pow_le_pow_left (h n) e

/-- Compose polynomial bounds with the same expression as their cost formula.
Identifiers name proofs of bounds and numerals denote constant functions. -/
syntax "bound_of% " term : term
macro_rules
  | `(bound_of% ($x)) => `(bound_of% $x)
  | `(bound_of% $x + $y) => `(add (bound_of% $x) (bound_of% $y))
  | `(bound_of% $x * $y) => `(multiply (bound_of% $x) (bound_of% $y))
  | `(bound_of% $x ^ $e:num) => `(power (bound_of% $x) $e)
  | `(bound_of% $c:num) => `(constant $c)
  | `(bound_of% $h:ident) => `($h)

end PESS.FiniteAbelianPolynomial
