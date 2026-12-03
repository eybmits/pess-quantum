import Analysis.RandomCentralGaussian

/-! The two disjoint copies in a planar sum give the square of the exact
one-dimensional lattice atom. The determinant and its constant use the
original, unnormalized sum of squared coefficients. -/
namespace PESSAnalysis.RandomLine
open scoped BigOperators
open RandomModularLaw (fiberMass)
open RandomInversion (total)
open RandomPlane (occurrences)
open RandomCentralGaussian (gram determinant)

def leftRow {I : Type*} (c : I → ℤ) : I ⊕ I → ℤ := Sum.elim c (fun _ => 0)
def rightRow {I : Type*} (c : I → ℤ) : I ⊕ I → ℤ := Sum.elim (fun _ => 0) c

def units {I : Type*} [Fintype I] (c : I → ℤ) : ℕ :=
  (Finset.univ.filter fun i => c i = 1 ∨ c i = -1).card

noncomputable def energy {I : Type*} [Fintype I] (c : I → ℤ) : ℝ := ∑ i, (c i : ℝ)^2

noncomputable def mass {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (u : ℤ) : ℝ :=
  (fiberMass (total (r := r) c) u : ℝ)

noncomputable def main {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) : ℝ :=
  Real.sqrt (6/Real.pi) / ((r : ℝ)*Real.sqrt (energy c))

theorem energy_nonneg {I : Type*} [Fintype I] (c : I → ℤ) : 0 ≤ energy c :=
  Finset.sum_nonneg fun _i _ => sq_nonneg _

theorem mass_nonneg {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (u : ℤ) : 0 ≤ mass r c u := by
  unfold mass fiberMass
  positivity

theorem both_balanced {I : Type*} [Fintype I] (c : I → ℤ) (hc : ∑ i,c i = 0) :
    (∑ i,leftRow c i) = 0 ∧ (∑ i,rightRow c i) = 0 := by
  simp [Fintype.sum_sum_type, leftRow, rightRow, hc]

theorem both_bounded {I : Type*} (c : I → ℤ) (hc : ∀ i, |(c i : ℝ)| ≤ 1) :
    (∀ i, |(leftRow c i : ℝ)| ≤ 1) ∧ (∀ i, |(rightRow c i : ℝ)| ≤ 1) := by
  constructor <;> intro i <;> cases i <;> simp [leftRow,rightRow,hc]

universe u

theorem both_axes {I : Type u} [Fintype I] (c : I → ℤ) :
    occurrences (leftRow c) (rightRow c) = units c ∧
    occurrences (rightRow c) (leftRow c) = units c := by
  classical
  unfold occurrences units
  have count {J : Type u} [Fintype J] (p : J → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ j, if p j then (1 : ℕ) else 0 := by simp
  constructor <;> rw [count,count,Fintype.sum_sum_type] <;>
    simp [leftRow, rightRow,RandomPlane.onAxis]

theorem gram_doubling {I : Type*} [Fintype I] (c : I → ℤ) :
    Real.sqrt (determinant (leftRow c) (rightRow c)) = energy c := by
  convert Real.sqrt_sq (energy_nonneg c) using 2
  simp [determinant,gram,Fintype.sum_sum_type,leftRow,rightRow,energy,sq]

/-- Equality of the counted fibers, before any asymptotics or square roots. -/
theorem independent_square {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) (u : ℤ) :
    fiberMass (fun w : I ⊕ I → Fin r => (total (leftRow c) w,total (rightRow c) w)) (u,u)
      = (fiberMass (total (r := r) c) u)^2 := by
  let f := total (r := r) c
  let T := fun z : (I → Fin r) × (I → Fin r) => (f z.1,f z.2)
  let e := Equiv.sumArrowEquivProdArrow I I (Fin r)
  have eqf : (fun w : I ⊕ I → Fin r => (total (leftRow c) w,total (rightRow c) w)) =
      fun w => T (e w) := by
    funext w
    simp [T,f,e,total,Fintype.sum_sum_type,leftRow,rightRow]
  rw [eqf]
  unfold fiberMass
  rw [Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := fun z => T z = (u,u)) e), Nat.card_congr e]
  let split : {z : (I → Fin r) × (I → Fin r) // T z = (u,u)} ≃
      {a : I → Fin r // f a=u} × {b : I → Fin r // f b=u} :=
    (Equiv.subtypeEquiv (Equiv.refl _) (fun z => Prod.ext_iff)).trans Equiv.subtypeProdEquivProd
  rw [Nat.card_congr split,Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul,sq]
  exact div_mul_div_comm _ _ _ _ |>.symm

theorem main_squared {I : Type*} [Fintype I] (r : ℕ) (c : I → ℤ) :
    main r c ^ 2 = (6/Real.pi) / ((r:ℝ)^2 * Real.sqrt (determinant (leftRow c) (rightRow c))) := by
  rw [gram_doubling,main,div_pow,mul_pow,Real.sq_sqrt (energy_nonneg c),Real.sq_sqrt (by positivity)]

/-- Relative error of a nonnegative mass is controlled by that of its square. -/
theorem recover_relative (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    |x-a|/a ≤ |x^2-a^2|/a^2 := by
  have h : x^2-a^2 = (x-a)*(x+a) := by ring
  rw [h,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x+a)]
  apply (div_le_div_iff₀ ha (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (x-a)) hx) ha.le]

end PESSAnalysis.RandomLine
