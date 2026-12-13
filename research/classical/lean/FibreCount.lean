import FreeRows
import Types

/-! Reconstruction on a fixed lifted graph. Select the free rows once, then
partition by their sequences. The remaining subfibre agrees on every row of
the level, allowing the conditional type estimate at the next step. -/

namespace PESS.ClassicalBridge.Matrices.Fibre
open Finset Submodule Module SparseProjection Typical Encoding ClassicalMass Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100001

variable {m : ℕ}

def choices (s : Finset (Columns m)) (k U : ℕ) : Prop :=
  ∀ j < nodes k, (s.image (fun v i => sumValue k j (v i))).card ^ 100000 ≤ U

theorem count_step (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (k : ℕ) (hk : k ≤ 4) (E : Submodule ℚ Rows) (hle : E ≤ level k)
    (he : fixed s E) (U R q : ℕ) (hu : 0 < U)
    (hq : nodes k + r (A v₀) B 1 E ≤ q + rank v₀ B k + finrank ℚ E)
    (hseq : choices s k U)
    (hrest : ∀ t ⊆ s, fixed t (level k) → t.card^100000 ≤ R) :
    s.card ^ 100000 ≤ U^q * R := by
  obtain ⟨I, hi, hdet⟩ := free_indices v₀ B k hk E hle
  let code (v : Columns m) (j : ↥I) (i : Fin m) := sumValue k j.val.val (v i)
  have hc : Fintype.card ↥I ≤ q := by rw [Fintype.card_coe]; omega
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.pow_le_pow_right hu hc))
  apply EmpiricalTypes.reconstruction_step s code 100000 U R (by decide)
  · intro j
    exact hseq j.val.val j.val.isLt
  · intro b _
    apply hrest _ (filter_subset _ _)
    intro v hv w hw
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    obtain ⟨hw, hw'⟩ := mem_filter.mp hw
    apply hdet v w (hg v hv) (hg w hw) (he v hv w hw)
    intro j hj i
    exact congrFun (congrFun (hv'.trans hw'.symm) ⟨j,hj⟩) i

theorem cut_step (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (k : ℕ) (hk : k ≤ 4) (U R : ℕ) (hu : 0 < U) (hseq : choices s k U)
    (hrest : ∀ t ⊆ s, fixed t (level k) → t.card^100000 ≤ R) :
    s.card ^ 100000 ≤ U^(nodes k - rank v₀ B k) * R := by
  apply count_step s v₀ B hg k hk ⊥ bot_le _ _ _ _ hu _ hseq hrest
  · intro v _ w _ x hx
    simp at hx
    rw [hx, map_zero, map_zero]
  · have hb := r_bounds (A v₀) B 1 ⊥
    simp at hb
    rw [hb]
    omega

def free (v : Columns m) (B : Map m) (k : ℕ) :=
  nodes (k+1) + rank v B (k+1) - rank v B k

theorem free_le (v : Columns m) (B : Map m) (k : ℕ) (hk : k < 4) :
    free v B k ≤ nodes (k+1) := by
  have hh : rank v B (k+1) ≤ rank v B k :=
    (increment (A v) B 1 (level_parent k hk)).1
  unfold free
  omega

theorem down_step (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (hg : ∀ v ∈ s, graph v₀ B = graph v B)
    (k : ℕ) (hk : k < 4) (hp : fixed s (level (k+1)))
    (U R : ℕ) (hu : 0 < U) (hseq : choices s k U)
    (hrest : ∀ t ⊆ s, fixed t (level k) → t.card^100000 ≤ R) :
    s.card ^ 100000 ≤ U^(free v₀ B k) * R := by
  apply count_step s v₀ B hg k (by omega) _ (level_parent k hk)
    hp _ _ _ hu _ hseq hrest
  rw [level_dim _ hk, twice k hk]
  change 2 * nodes (k+1) + rank v₀ B (k+1) ≤
    free v₀ B k + rank v₀ B k + nodes (k+1)
  unfold free
  omega

/-- Count a polynomial histogram factor once for each possible free row.
There are at most sixteen across a complete reconstruction. -/
theorem combine (p m u v n N r : ℕ) (hp : 0 < p) (h : n+r ≤ N) :
    (p * 2^(u*m))^n * (p^r * 2^(v*m)) ≤ p^N * 2^((n*u+v)*m) := by
  calc
    _ = p^(n+r) * 2^((n*u+v)*m) := by
      rw [mul_pow, pow_add p, ← pow_mul, add_mul, pow_add 2,
        show u*m*n = n*u*m by ring]
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)

end
end PESS.ClassicalBridge.Matrices.Fibre

#print axioms PESS.ClassicalBridge.Matrices.Fibre.count_step
#print axioms PESS.ClassicalBridge.Matrices.Fibre.cut_step
#print axioms PESS.ClassicalBridge.Matrices.Fibre.down_step
#print axioms PESS.ClassicalBridge.Matrices.Fibre.combine
