import Analysis.FiniteAbelianCollisionSolver
import Analysis.FiniteAbelianCollisionWidths

/-! Scale control uses public dimensions only. Every scale in the
loop fits the sampler range, and trimming leaves at most a polynomial
times the group order. -/
namespace PESS.FiniteAbelianCollision
open scoped BigOperators
open FiniteAbelianExcess FiniteAbelianCoefficients
noncomputable section
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

variable {k m : ℕ} (q : Fin k → ℕ) [∀ j, NeZero (q j)]
variable (d : Fin m → ℕ) (a : ∀ i, Fin (d i) → Group q)
open DenseAlgorithmLaw QuantumUniformSolver FiniteAbelianResourceSize FiniteAbelianPolynomial
local notation "Q₀" => Fintype.card (Group q)
local notation "M₀" => (∏ i,d i)
local notation "V₀" => value d a
local notation "F₀" => FiniteAbelianSampler.surplus d a

theorem scales (N B : ℕ) (hn : 0 < N) (hb : B ∈ guessSchedule N) : 0 < B ∧ B ≤ 2*N := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  have H := List.mem_range.mp hi
  refine ⟨by positivity, (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show i ≤ Nat.log2 N+1 by omega)).trans ?_⟩
  rw [pow_succ]
  have := Nat.log2_self_le hn.ne'
  omega

omit [∀ j, NeZero (q j)] in
theorem num_scales (hn : 0<M₀) :
    (guessSchedule M₀).length ≤ length q d+2 := by
  rw [guessSchedule,List.length_map,List.length_range]
  have H := (Nat.log2_self_le hn.ne').trans (sizes q d).2
  exact Nat.add_le_add_right ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp H) _

theorem shrink_length (hp : Q₀ < M₀) : length q (shrunk q d hp) ≤ length q d := by
  unfold length
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Finset.sum_le_sum fun i _ => (shrink_spec q d hp).1 i) _) _

theorem sqrt_order (hp : Q₀ < M₀) :
    Real.sqrt (2*((∏ i,shrunk q d hp i:ℕ):ℝ)) ≤
      (2*(length q d:ℝ)+1)*Real.sqrt Q₀ := by
  let L := length q d
  have h : (∏ i,shrunk q d hp i) ≤ Q₀ * L :=
    (shrink_spec q d hp).2.2.trans (Nat.mul_le_mul_left _ (by unfold L length; omega))
  apply le_trans (b:=Real.sqrt ((2*(L:ℝ)+1)^2 * Q₀))
  · apply Real.sqrt_le_sqrt
    have H := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_mul] at H
    have W : 2*(L:ℝ) ≤ (2*(L:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) L]
    nlinarith [mul_le_mul_of_nonneg_right W (Nat.cast_nonneg (α:=ℝ) Q₀)]
  · rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

theorem envelope {f : ℕ → ℕ} (h : Bounded f) :
    ∃ g, Bounded g ∧ ∀ m n, m ≤ n → f m ≤ g n := by
  obtain ⟨C,t,H⟩ := h
  refine ⟨fun n => C*(n+1)^t,⟨C,t,fun _ => le_rfl⟩,fun i j hle => (H i).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hle) _)

end
end PESS.FiniteAbelianCollision
