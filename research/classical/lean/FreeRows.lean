import FibresMap
import Typical

/-! Free block sequences for a fixed lifted graph. A single set of free
indices works simultaneously for every two members of a fibre. -/

namespace PESS.ClassicalBridge.Matrices.Fibre
open Finset Submodule Module SparseProjection Typical Encoding ClassicalMass Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100001

abbrev Rows := Fin 16 → ℚ
abbrev Map (m : ℕ) := Rows →ₗ[ℚ] (Fin m → ℚ)
def nodes (k : ℕ) := 16 / 2^k

variable {m : ℕ}

theorem size (k : ℕ) (hk : k ≤ 4) : nodes k * 2^k = 16 := by
  interval_cases k <;> decide

theorem twice (k : ℕ) (hk : k < 4) : nodes k = 2 * nodes (k+1) := by
  interval_cases k <;> decide

def level (k : ℕ) : Submodule ℚ Rows :=
  if h : k ≤ 4 then blocks ℚ (nodes k) (2^k) (size k h) else ⊥

def rank (v : Columns m) (B : Map m) (k : ℕ) : ℕ := r (A v) B 1 (level k)

theorem level_dim (k : ℕ) (hk : k ≤ 4) : finrank ℚ (level k) = nodes k := by
  rw [level, dite_eq_left hk, block_dimension]

theorem level_zero : level 0 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [level_dim _ (by decide), finrank_pi, Fintype.card_fin]
  rfl

theorem level_parent (k : ℕ) (hk : k < 4) : level (k+1) ≤ level k := by
  unfold level
  rw [dite_eq_left (show k+1 ≤ 4 by omega), dite_eq_left (show k ≤ 4 by omega)]
  have hp {a b d e : ℕ} (h : a * d = 16) (g : b * e = 16)
      (ha : a = 2*b) (he : e = d*2) : blocks ℚ b e g ≤ blocks ℚ a d h := by
    subst a e
    exact parent_le ℚ h g
  exact hp _ _ (twice k hk) (pow_succ 2 k)

def basis (k : ℕ) (hk : k ≤ 4) (j : Fin (nodes k)) : Rows :=
  repeatBlocks ℚ (size k hk) (Pi.basisFun ℚ _ j)

theorem basis_span (k : ℕ) (hk : k ≤ 4) :
    span ℚ (Set.range (basis k hk)) = level k := by
  rw [level, dite_eq_left hk]
  exact indicator_span ℚ (size k hk)

theorem basis_mem (k : ℕ) (hk : k ≤ 4) (j : Fin (nodes k)) :
    basis k hk j ∈ level k := by
  rw [← basis_span k hk]
  exact subset_span (Set.mem_range_self _)

theorem basis_entry (k : ℕ) (hk : k ≤ 4) (j : Fin (nodes k)) (i : Fin 16) :
    basis k hk j i = if blockIndex (size k hk) i = j then 1 else 0 := by
  change Pi.basisFun ℚ _ j (blockIndex _ i) = _
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem sumValue_range (k j : ℕ) (c : Column) :
    sumValue k j c = ∑ i ∈ range (2^k), (row c (j*2^k+i)).val := by
  induction k generalizing j with
  | zero => simp [sumValue, symbol]
  | succ k ih =>
    have h : sumValue (k+1) j c = sumValue k (2*j) c + sumValue k (2*j+1) c := by
      simp only [sumValue, symbol, List.map_append, List.sum_append]
    rw [h, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      rw [show 2*j*2^k+i = j*(2^k+2^k)+i by ring]
    · apply sum_congr rfl
      intro i _
      rw [show (2*j+1)*2^k+i = j*(2^k+2^k)+(2^k+i) by ring]

private theorem offset_lt (k : ℕ) (hk : k ≤ 4) (j : Fin (nodes k))
    (i : ℕ) (hi : i ∈ range (2^k)) : j.val*2^k + i < 16 := by
  have h := Nat.mul_le_mul_right (2^k) j.isLt
  rw [show j.val.succ = j.val + 1 from rfl, add_mul, one_mul, size k hk] at h
  exact (Nat.add_lt_add_left (mem_range.mp hi) _).trans_le h

/-- Row indicator evaluation is the actual sum used by the empirical test. -/
theorem A_basis (v : Columns m) (k : ℕ) (hk : k ≤ 4) (j : Fin (nodes k)) (t : Fin m) :
    A v (basis k hk j) t = (sumValue k j (v t) : ℚ) := by
  rw [A_apply, sumValue_range, Int.cast_sum]
  simp_rw [basis_entry, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  symm
  let f (i : ℕ) (hi : i ∈ range (2^k)) : Fin 16 :=
    ⟨j.val*2^k+i, offset_lt k hk j i hi⟩
  apply sum_bij f
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
    change (j.val*2^k+i)/2^k = j.val
    rw [Nat.mul_comm j.val, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
  · intro i hi i' hi' h
    exact Nat.add_left_cancel (congrArg Fin.val h)
  · intro i hi
    have he : i.val/2^k = j.val := congrArg Fin.val (mem_filter.mp hi).2
    refine ⟨i.val%2^k, mem_range.mpr (Nat.mod_lt _ (by positivity)), Fin.ext ?_⟩
    change j.val*2^k + i.val%2^k = i.val
    rw [← he, Nat.mul_comm, Nat.div_add_mod]
  · intro i hi
    simp only [row, Nat.mod_eq_of_lt (offset_lt k hk j i hi)]
    rfl

/-- Two matrices agree on every row combination belonging to this subspace. -/
def agree (E : Submodule ℚ Rows) (v w : Columns m) : Prop :=
  ∀ x ∈ E, A v x = A w x

def fixed (s : Finset (Columns m)) (E : Submodule ℚ Rows) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, agree E v w

def graph (v : Columns m) (B : Map m) := lifts (A v) B 1

theorem agree_seq {s : Finset (Columns m)} (k : ℕ) (hk : k ≤ 4)
    (j : ℕ) (hj : j < nodes k) (h : fixed s (level k)) :
    ∀ v ∈ s, ∀ w ∈ s, ∀ i, sumValue k j (v i) = sumValue k j (w i) := by
  intro v hv w hw i
  have he := congrFun (h v hv w hw _ (basis_mem k hk ⟨j,hj⟩)) i
  rw [A_basis, A_basis] at he
  exact_mod_cast he

theorem fixed_zero (s : Finset (Columns m)) (h : fixed s (level 0)) :
    s.card ^ 100000 ≤ 1 := by
  have hc : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    apply A_injective
    apply LinearMap.ext
    intro x
    exact h v hv w hw x (by rw [level_zero]; exact mem_top)
  exact (Nat.pow_le_pow_left hc _).trans_eq (one_pow _)

/-- A single set of free indices for any two members of a lifted fibre.
At the first cut take E = ⊥. At a descent step use the parent space. -/
theorem free_indices (v₀ : Columns m) (B : Map m) (k : ℕ) (hk : k ≤ 4)
    (E : Submodule ℚ Rows) (hle : E ≤ level k) :
    ∃ I : Finset (Fin (nodes k)),
      I.card + rank v₀ B k + finrank ℚ E ≤ nodes k + r (A v₀) B 1 E ∧
      ∀ v w : Columns m, graph v₀ B = graph v B → graph v₀ B = graph w B →
        agree E v w →
        (∀ j ∈ I, ∀ i, sumValue k j.val (v i) = sumValue k j.val (w i)) →
        agree (level k) v w := by
  let T := level k ⊓ constraints (A v₀) B 1
  obtain ⟨I, hc, h⟩ := choose_free (basis k hk) (level k) (T ⊔ E)
    (basis_span k hk) (sup_le inf_le_left hle)
  refine ⟨I, ?_, ?_⟩
  · have ha := T.finrank_sup_add_finrank_inf_eq E
    have hh : T ⊓ E = E ⊓ constraints (A v₀) B 1 := by
      unfold T
      rw [inf_right_comm, inf_eq_right.mpr hle]
    rw [hh] at ha
    rw [level_dim _ hk] at hc
    change I.card + finrank ℚ T + finrank ℚ E ≤
      nodes k + finrank ℚ (E ⊓ constraints (A v₀) B 1 : Submodule ℚ Rows)
    omega
  · intro v w hv hw he hi
    have hT : T ≤ (A v).eqLocus (A w) := by
      intro x hx
      exact (fixed_fibre _ _ _ _ _ hv hx.2).symm.trans
        (fixed_fibre _ _ _ _ _ hw hx.2)
    have hI (j : Fin (nodes k)) (hj : j ∈ I) : basis k hk j ∈ (A v).eqLocus (A w) := by
      change A v (basis k hk j) = A w (basis k hk j)
      funext i
      rw [A_basis, A_basis, hi j hj i]
    exact fun _ hx => h _ (sup_le hT (fun x hx => he x hx)) hI hx

theorem fixed_root (s : Finset (Columns m)) (v₀ : Columns m) (B : Map m)
    (h : ∀ v ∈ s, graph v₀ B = graph v B)
    (hr : rank v₀ B 4 = 1) : fixed s (level 4) := by
  have he : level 4 ⊓ constraints (A v₀) B 1 = level 4 := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    rw [level_dim 4 (by decide)]
    exact hr.ge
  intro v hv w hw x hx
  have hx' : x ∈ constraints (A v₀) B 1 := (inf_eq_left.mp he) hx
  exact (fixed_fibre _ _ _ _ _ (h v hv) hx').symm.trans
    (fixed_fibre _ _ _ _ _ (h w hw) hx')

end
end PESS.ClassicalBridge.Matrices.Fibre

#print axioms PESS.ClassicalBridge.Matrices.Fibre.A_basis
#print axioms PESS.ClassicalBridge.Matrices.Fibre.agree_seq
#print axioms PESS.ClassicalBridge.Matrices.Fibre.free_indices
#print axioms PESS.ClassicalBridge.Matrices.Fibre.fixed_zero
#print axioms PESS.ClassicalBridge.Matrices.Fibre.fixed_root
