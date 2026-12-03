import PESS.QuantumApproximateExecution

/-! Clean phase queries for the nested Grover search in the polynomial-space
note. Work registers and an arbitrary external reference register are explicit.
The error is only required on clean ideal inputs. -/
namespace PESS.NestedSearch
open scoped BigOperators

abbrev State (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

def sign {V : Type*} [Neg V] (b : Bool) (x : V) := if b then -x else x

noncomputable def phase {W : Type*} [Fintype W] (read : W → Bool) (v : State W) : State W :=
  WithLp.toLp 2 (fun i => sign (read i) (v i))

noncomputable def badMass {W : Type*} [Fintype W] (read : W → Bool) (b : Bool) (v : State W) : ℝ :=
  ∑ i, if read i = b then 0 else ‖v i‖^2

noncomputable def cleaned {W : Type*} [Fintype W] (U : State W ≃ₗᵢ[ℂ] State W)
    (read : W → Bool) (v : State W) : State W := U.symm (phase read (U v))

private theorem sign_scalar (s t : Bool) (z : ℂ) :
    ‖sign s z - sign t z‖^2 = 4*(if s=t then 0 else ‖z‖^2) := by
  cases s <;> cases t <;> simp [sign]
  · rw [show z + z = (2:ℂ)*z by ring, Complex.norm_mul]
    norm_num
    ring
  · rw [show -z-z = -(2*z) by ring,norm_neg,Complex.norm_mul]
    norm_num
    ring

/-- Compute, phase, and uncompute have squared vector error exactly four
times the probability of a wrong flag. U may use an arbitrary workspace. -/
theorem clean_error {W : Type*} [Fintype W] (U : State W ≃ₗᵢ[ℂ] State W)
    (read : W → Bool) (b : Bool) (v : State W) :
    ‖cleaned U read v - sign b v‖^2 = 4 * badMass read b (U v) := by
  have hv : U (sign b v) = sign b (U v) := by cases b <;> simp [sign]
  have hcoord (i : W) : (sign b (U v)) i = sign b ((U v) i) := by
    cases b <;> simp [sign]
  rw [← U.norm_map (cleaned U read v - sign b v),U.map_sub,cleaned,U.apply_symm_apply,hv,
    EuclideanSpace.norm_sq_eq,badMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖sign (read i) (U v i) - sign b (U v) i‖^2 = _
  rw [hcoord]; exact sign_scalar _ _ _

noncomputable def attach {A R W : Type*} [Fintype A] [Fintype R] [Fintype W]
    (ψ : State (A × R)) (v : A → State W) : State ((A × R) × W) :=
  WithLp.toLp 2 (fun arw => ψ arw.1 * v arw.1.1 arw.2)

/-- Orthogonal address sectors add their squared errors, even when the address
is entangled with a spectator. No uniform initial address distribution is needed. -/
theorem sector_error {A R W : Type*} [Fintype A] [Fintype R] [Fintype W]
    (ψ : State (A × R)) (u v : A → State W) :
    ‖attach ψ u - attach ψ v‖^2 =
      ∑ ar : A × R, ‖ψ ar‖^2 * ‖u ar.1-v ar.1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ar _
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖ψ ar * (u ar.1) i - ψ ar * (v ar.1) i‖^2 = ‖ψ ar‖^2 * ‖(u ar.1) i-(v ar.1) i‖^2
  rw [← mul_sub,Complex.norm_mul,mul_pow]

theorem coherent_query {A R W : Type*} [Fintype A] [Fintype R] [Fintype W]
    (ψ : State (A × R)) (unit : ‖ψ‖ = 1) (U : A → State W ≃ₗᵢ[ℂ] State W)
    (read : W → Bool) (mark : A → Bool) (v : State W) (ε : ℝ) (hε : 0 ≤ ε)
    (accuracy : ∀ a, badMass read (mark a) (U a v) ≤ ε) :
    ‖attach ψ (fun a => cleaned (U a) read v) - attach ψ (fun a => sign (mark a) v)‖ ≤
      2*Real.sqrt ε := by
  have sq := sector_error ψ (fun a => cleaned (U a) read v) (fun a => sign (mark a) v)
  simp only [clean_error] at sq
  have sum : (∑ ar, ‖ψ ar‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,unit]; norm_num
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun (ar : A × R) _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (accuracy ar.1) (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg ‖ψ ar‖))
  rw [← Finset.sum_mul,sum,one_mul] at b
  nlinarith only [sq,b,Real.sq_sqrt hε,Real.sqrt_nonneg ε,
    norm_nonneg (attach ψ (fun a => cleaned (U a) read v) - attach ψ (fun a => sign (mark a) v))]

def evolution {X : Type*} (step : ℕ → X → X) (start : X) : ℕ → X
  | 0 => start
  | t+1 => step t (evolution step start t)

/-- Hybrid bound along an ideal clean execution. Approximate queries may leave
garbage and need only be nonexpansive on the resulting actual evolutions. -/
theorem hybrid {X : Type*} [PseudoMetricSpace X] (real ideal : ℕ → X → X) (start : X)
    (ε : ℝ) (stable : ∀ t x y, dist (real t x) (real t y) ≤ dist x y)
    (one : ∀ t, dist (real t (evolution ideal start t)) (ideal t (evolution ideal start t)) ≤ ε)
    (queries : ℕ) : dist (evolution real start queries) (evolution ideal start queries) ≤ queries*ε := by
  induction queries with
  | zero => simp [evolution]
  | succ t ih =>
    dsimp only [evolution]
    have h := dist_triangle (real t (evolution real start t)) (real t (evolution ideal start t))
      (ideal t (evolution ideal start t))
    have h' := stable t (evolution real start t) (evolution ideal start t)
    push_cast
    linarith [one t]
end PESS.NestedSearch
